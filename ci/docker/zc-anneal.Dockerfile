# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a AS tool-builder

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ARG PIN_RUST_TOOLCHAINS__STABLE
ARG PIN_ANNEAL_PIN__VERSION
ARG PIN_ANNEAL_PIN__RELEASE_TAG
ARG PIN_ANNEAL_PIN__CRATE_SHA256
ARG PIN_ANNEAL_PIN__TOOLCHAIN_TAG
ARG PIN_ANNEAL_PIN__TOOLCHAIN_ASSET
ARG PIN_ANNEAL_PIN__TOOLCHAIN_SHA256

ENV CARGO_NET_RETRY=10 \
    RUSTUP_MAX_RETRIES=10 \
    RUSTUP_HOME=/usr/local/rustup \
    CARGO_HOME=/usr/local/cargo \
    PATH="/usr/local/cargo/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    build-essential \
    pkg-config \
    libssl-dev \
    python3 \
    zstd \
    && rm -rf /var/lib/apt/lists/*

RUN mkdir -p /tmp/dl/crate-src /out-bin /opt/anneal-cache && \
    test "${PIN_ANNEAL_PIN__RELEASE_TAG}" = "anneal-v${PIN_ANNEAL_PIN__VERSION}" && \
    curl -fsSL --retry 3 -o /tmp/dl/rustup-init \
      "https://static.rust-lang.org/rustup/archive/1.29.3/x86_64-unknown-linux-gnu/rustup-init" && \
    echo "b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55  /tmp/dl/rustup-init" | sha256sum -c - && \
    chmod 0755 /tmp/dl/rustup-init && \
    /tmp/dl/rustup-init -y --default-toolchain "${PIN_RUST_TOOLCHAINS__STABLE}" --profile minimal --no-modify-path && \
    curl -fsSL --retry 3 -o /tmp/dl/cargo-anneal.crate \
      "https://static.crates.io/crates/cargo-anneal/cargo-anneal-${PIN_ANNEAL_PIN__VERSION}.crate" && \
    echo "${PIN_ANNEAL_PIN__CRATE_SHA256}  /tmp/dl/cargo-anneal.crate" | sha256sum -c - && \
    tar -xzf /tmp/dl/cargo-anneal.crate -C /tmp/dl/crate-src && \
    python3 -I -B -c 'import pathlib, sys, tomllib; ver, tc_tag, tc_asset, tc_sha = sys.argv[1:5]; want_url = f"https://github.com/google/anneal/releases/download/{tc_tag}/{tc_asset}"; manifest = tomllib.loads(pathlib.Path(f"/tmp/dl/crate-src/cargo-anneal-{ver}/Cargo.toml").read_text(encoding="utf-8")); entries = [e for e in manifest["package"]["metadata"]["exocrate"] if e.get("os") == "linux" and e.get("arch") == "x86_64"]; assert len(entries) == 1 and entries[0]["url"] == want_url and entries[0]["sha256"] == tc_sha, (entries, want_url, tc_sha)' \
      "${PIN_ANNEAL_PIN__VERSION}" \
      "${PIN_ANNEAL_PIN__TOOLCHAIN_TAG}" \
      "${PIN_ANNEAL_PIN__TOOLCHAIN_ASSET}" \
      "${PIN_ANNEAL_PIN__TOOLCHAIN_SHA256}" && \
    cargo "+${PIN_RUST_TOOLCHAINS__STABLE}" install --locked \
      --path "/tmp/dl/crate-src/cargo-anneal-${PIN_ANNEAL_PIN__VERSION}" && \
    install -Dm0755 /usr/local/cargo/bin/cargo-anneal /out-bin/cargo-anneal && \
    curl -fsSL --retry 3 -o "/tmp/dl/${PIN_ANNEAL_PIN__TOOLCHAIN_ASSET}" \
      "https://github.com/google/anneal/releases/download/${PIN_ANNEAL_PIN__TOOLCHAIN_TAG}/${PIN_ANNEAL_PIN__TOOLCHAIN_ASSET}" && \
    echo "${PIN_ANNEAL_PIN__TOOLCHAIN_SHA256}  /tmp/dl/${PIN_ANNEAL_PIN__TOOLCHAIN_ASSET}" | sha256sum -c - && \
    XDG_CACHE_HOME=/opt/anneal-cache /out-bin/cargo-anneal setup --local-archive "/tmp/dl/${PIN_ANNEAL_PIN__TOOLCHAIN_ASSET}" && \
    chmod -R a+rX /opt/anneal-cache && \
    rm -rf /tmp/dl /usr/local/cargo/registry /usr/local/cargo/git \
      /usr/local/rustup/downloads /usr/local/rustup/tmp

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV ANNEAL_PREINSTALLED_CACHE=/opt/anneal-cache \
    PATH="/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    bubblewrap \
    python3 \
    zstd \
    && rm -rf /var/lib/apt/lists/*

COPY --from=tool-builder /out-bin/cargo-anneal /usr/local/bin/cargo-anneal
COPY --from=tool-builder /opt/anneal-cache /opt/anneal-cache
