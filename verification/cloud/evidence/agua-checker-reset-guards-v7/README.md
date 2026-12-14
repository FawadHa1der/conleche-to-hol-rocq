# Numeric name promotion after reflagging

The [build](build.tar.gz) reached 880 of 1,019 modules including reused
compiles. The next module failed. No recursive check ran.

AguaLArenaPersistentNumberActual could not rewrite the selected handle
with a flag projection on one side and false on the other. Simplifying
only the reflag projection in the handle lemma aligns the two terms.
The next incremental build compiled this change.

The [diagnostics](diagnostics.tar.gz) retain the trial sources, logs and
receipts without copied object files. They give no kernel acceptance.
