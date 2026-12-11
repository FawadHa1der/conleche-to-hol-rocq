The complete boundary journal is 106,489,530 bytes, above GitHub's individual-file
limit. Its lossless gzip copy is retained here. The original remains unchanged
in the current workspace. `manifest.json` records full original hashing and full
gzip readback against SHA25672e602e6cfb900e88c5804f2023260ca8194482d6427fbc502b53dd540ec8c27.

After cloning, restore the exact missing journal before reviewing its references:

```sh
python3 verification/cloud/evidence/persistent-string-promotion-final-boundary-v8-report-portable-v1/restore.py
```

The helper verifies an existing journal without overwriting it. This portable
metadata copy does not preserve or accept the failed native proof generation.
