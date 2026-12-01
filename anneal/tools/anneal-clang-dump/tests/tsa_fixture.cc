// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// C++20 fixture exercising Clang Thread Safety Analysis (TSA) attributes for
// `anneal-clang-dump --tsa-hints-output`.

class __attribute__((capability("mutex"))) Mutex {
 public:
  void Lock() __attribute__((acquire_capability())) {}
  void Unlock() __attribute__((release_capability())) {}
  void LockShared() __attribute__((acquire_shared_capability())) {}
  void UnlockShared() __attribute__((release_shared_capability())) {}
};

class __attribute__((scoped_lockable)) ScopedLock {
 public:
  explicit ScopedLock(Mutex *m) __attribute__((acquire_capability(m)))
      : mu_(m) {
    mu_->Lock();
  }
  ~ScopedLock() __attribute__((release_capability())) { mu_->Unlock(); }

 private:
  Mutex *mu_;
};

Mutex g_mu;
int g_total __attribute__((guarded_by(g_mu))) = 0;
int *g_slot __attribute__((pt_guarded_by(g_mu))) = nullptr;

struct Counter {
  Mutex mu_;
  int value_ __attribute__((guarded_by(mu_))) = 0;
  int *ptr_ __attribute__((pt_guarded_by(mu_))) = nullptr;
  int *dual_ __attribute__((guarded_by(mu_)))
      __attribute__((pt_guarded_by(g_mu))) = nullptr;
  static int shared_count_ __attribute__((guarded_by(g_mu)));

  void inc() __attribute__((exclusive_locks_required(mu_)));

  int read() const __attribute__((shared_locks_required(mu_))) {
    return value_;
  }

  int sync_add() __attribute__((requires_capability(mu_, g_mu))) {
    value_ += g_total;
    shared_count_ += 1;
    return value_;
  }

  int reset() __attribute__((locks_excluded(mu_))) {
    mu_.Lock();
    int old = value_;
    value_ = 0;
    mu_.Unlock();
    return old;
  }

  int read_via_scoped_lock() __attribute__((locks_excluded(mu_))) {
    ScopedLock lock(&mu_);
    return value_;
  }
};

int Counter::shared_count_ = 0;

// Out-of-line definition without repeating the attribute, verifying
// redeclaration attribute collection.
void Counter::inc() {
  value_ += 1;
  if (ptr_ != nullptr) {
    *ptr_ += 1;
  }
}

[[clang::requires_capability(g_mu)]] int bump_global() {
  g_total += 1;
  if (g_slot != nullptr) {
    *g_slot += 1;
  }
  return g_total;
}

int free_unlocked(Counter *c) __attribute__((locks_excluded(g_mu))) {
  g_mu.Lock();
  int v = bump_global();
  g_mu.Unlock();
  return v + (c != nullptr ? 1 : 0);
}
