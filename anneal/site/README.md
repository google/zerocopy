<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal landing page

This directory holds the [Zola](https://www.getzola.org/) source for Anneal's
landing page, published at <https://google.github.io/zerocopy/anneal/>.

## Preview locally

Install the Zola version pinned in
[`install-zola/action.yml`](../../.github/actions/install-zola/action.yml),
then run the following from this directory:

```sh
zola serve
```

## Deployment

GitHub Pages serves one site per repository, and each deployment replaces the
whole site. The landing page therefore shares `google.github.io/zerocopy` with
Zerocopy's Rustdoc (at `/`) and the benchmark dashboards (at `/bench/`).
[`docs.yml`](../../.github/workflows/docs.yml) builds this site into the
`anneal/` subdirectory of that combined site and deploys everything together.
Do not deploy this site on its own; doing so would remove the rest.
