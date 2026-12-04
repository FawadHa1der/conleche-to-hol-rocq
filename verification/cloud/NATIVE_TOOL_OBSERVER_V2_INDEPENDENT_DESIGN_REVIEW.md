# Independent design review: selected Lean/Lake observer V2

The V2 interface correction passes independent design review and closes finding OBS-V1-01. No blocking design inconsistency remains in the requested correction. This clearance covers the source-derived interface design only; it authorizes no observer implementation, runtime observation, resource allocation, helper build or acceptance.

The reviewed document is `6435944506133b90efd1798e99c439409116e645e7b852a2ea9203b75cb0be76`, design `ae7c9e204643ac320699723b24ee067d1333dc84f1b79e74974cd32f7cb0cc8a`, manifest `a77caaa8edaa630974f5d3ea10e49e00dc9b2a876bc1ef487099cbdb5c2e2814`, and source freeze `a0c45db83c9822be92b561f4f62a24b53292aa25bbd074a3b70ef07ba3887d5a`. The frozen V1 rejection `c8054091...` and root disposition `53a04135...` remain preserved; this review does not retroactively clear V1.

## Correction and source derivation

V2 adds exactly `LAKE_CACHE_KEY`, `LAKE_CACHE_ARTIFACT_ENDPOINT`, `LAKE_CACHE_REVISION_ENDPOINT` and `LAKE_CACHE_SERVICE`, in that order immediately after `LAKE_NO_CACHE`, to the common Environment vector used by both lanes. The vector contains40 unique names and covers all24 selected Linux `Env.vars` assignment names. Comparing the complete V1 and V2 raw schemas shows only those four additions and the explicit `selected_tool_observation_raw_v2` tag change. Existing field types, exact ordering, limits, fixed nonlocal-name vectors, ACK protocol and lane argv are unchanged. V1 records cannot be accepted as V2.

Both retained releases were checked independently against their repository source snapshots. Their `Env.compute` branches use `Option.map` on the four `IO.getEnv` results. For the selected policy, independently established absence means None; each mapping retains None. The cache-directory updates do not assign any of these four fields. `baseVars` emits each named pair explicitly, including None, and `vars` retains those ordered pairs. The actual source-defined config-free `lake env` branch supplies `config.lakeEnv.vars` to `IO.Process.spawn`; the retained `SpawnArgs.env` contract states that None removes an inherited entry, Some sets it, and assignments are applied left to right. The explicit `.toml` path uses direct existence testing instead of an implicit configuration-language fallback.

The design correctly requires four distinct checks for each name: independently authenticate outer absence; require its explicit null in A's common Environment; require its explicit null in A's assignment vector; and require its explicit null in B's common Environment. Missing names do not prove absence. A present empty string, whitespace string or literal text `null` remains a string and fails the selected null constraint. Source trimming, URL handling and cache-service conversion are descriptions of inadmissible set-input branches, not permission to normalize a set value into absence. The outer boundary rejects inherited presence by name without recording rejected values.

This is conditional source reasoning. It does not establish runtime `IO.getEnv`, `Env.compute`, process-spawn behavior or loaded symbol providers for the selected binaries. The two lanes must still observe their values under independently authenticated constructed environments. B must not recompute `Env.compute` after Lake forwarding, which would observe a different augmented environment. Neither lane may borrow values from the other installation.

## Preserved open gates

Prerequisite D remains unmet: both successful actual default audits are still required, together with the actual independent V2 stage audit, before this observer workflow creates outputs. The parent-reported ConAgua build/freshness exits do not satisfy D because the default worker rejected the existing admitted declarations. This review did not reopen that attempt. The separate explicit-target investigation does not waive D or authorize the helper observer workflow.

The unchanged loader boundary does not infer Lake's capability from its Lean child. Selected native-provider equivalence, tool/source provenance, exact Lean CLI/import startup behavior, complete prefix/transitive artifact authentication and future workspace resolution remain open. The preserved ACK/process-map protocol supplies a finite observation point, not an atomic loader theorem or complete monitoring of transient events. Path/alias identities and exact emitted strings remain separate requirements; no filename matching, normalization or order-insensitive comparison is substituted.

No actual constructed environment, tool fact, capability, runtime observation, registry, private path, runner receipt, provider determination, successful-default/stage certificate or resource plan is supplied. All15 actual-binding fields remain null. The earlier resource proposal remains unmeasured and unapproved. No broader worker/observer/auditor implementation follows from this review.

## Independent verification

A separately written repository-only metadata/projection audit rehashed95 files before and after review. It preserved all83 V1 root-review inputs, verified54 retained source snapshots against two saved distribution inventories, and checked all118 source-definition anchors, including the original96 unchanged anchors. The current tool prefix, binary, build, process state and environment were never read.

Independent fictional-map checks distinguish a change to each of the24 emitted names. Sixteen null-versus-string examples that V1 could not distinguish are distinct under V2, including empty and whitespace strings. Four omitted/duplicate/reordered/extra name vectors differ from the normative vector. These are finite design/projection checks, not execution of a probe, actual parser, environment constructor or auditor. No actual environment value was collected or reported.

The design files and earlier evidence remain unchanged. Independent design clearance is confined to this correction; root design disposition, implementation review, all actual prerequisites, runtime/provider checks, resource approval and proof/full-port acceptance remain outstanding.
