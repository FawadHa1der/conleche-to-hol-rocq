Selected successor is `build.draft04.py`, SHA60475ee4c36b4c8bbbdfde254b79bd7b0efb1b95c34d5fd39fdff57ec88c515a.

This supersedes draft03 only for held source parameter validation: all four fixed
source-root reviews now explicitly reject `execution_authorization=True`, just
as additional shallow source-review authorities already do. A missing execution
flag remains non-authorizing; `issuer` must still be explicitly `root`.
Four rehashed positive-authority mutations were added to the 85 checks. No runtime
issuer/confirmer transformation, helper fragment, count, cap, schema, insertion
site or template rule changed. The original draft03 freeze remains untouched.
