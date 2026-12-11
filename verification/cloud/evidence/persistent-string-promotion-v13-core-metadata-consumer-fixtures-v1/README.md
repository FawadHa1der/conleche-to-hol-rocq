# Core metadata consumer author fixtures

Thirty-seven author tests passed in final observed tool return `47dc6b`, exit 0. The final suite asserts exact metadata fragment `784a426b…`, builder `2399b15d…`, fixed summary contract `016d30d8…`, and fixed policy `de41922a…`. This packet is source test authorship, not independent source review.

The loader tests execute only the pure summary source using its real bounded source and policy metadata. They verify both implementation pins, exact source bytes, fixed policy binding and absence of a fallback when either pin or byte string differs. The production integration fragment calls the public `validate_summary` API only.

Census and witness fixtures use `/fictional/` paths, a tiny private policy and independently constructed fictional summaries. A test-only loader adapter invokes the exact summary contract's private policy-parameterized algebra. This adapter is never embedded in production code and authenticates no provider operation or actual physical census.

The original capture fixture has two physical inputs totaling 20 bytes. Its provider census adds the exact authenticated generated history. The writer fixture validates that original complete subset and then the expanded map with an additional control. Tests reject wrong subset hashes or inventory sizes, boolean sizes, incomplete inventories, changed history bytes, malformed logical witnesses/accounting, unknown fields and incorrect phase modes. The original physical pass map is never replaced by the summary's claimed census.

The three strengthened inventory/history/preparation read blocks are extracted as inert literals from the pinned builder. Tests execute only these blocks against an in-memory reader. Each later byte mutation is rejected even after a simulated earlier successful hash, and each fixed output path remains required. No confirmer or post module top level runs.

The first passing run `e81404` preceded the final builder pin. Its exact tool return and test source are retained as provisional evidence. The final run adds the exact builder assertion; no failing run occurred in this packet.

No provider, payload, archive, process scan, capture, preparation, operational consumer, acceptance creation, or Git operation ran. All execution/proof/full-port acceptance flags remain false. Independent review remains a separate root-assigned step.
