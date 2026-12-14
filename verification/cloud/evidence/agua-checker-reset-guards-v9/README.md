# Name-promotion memo write frames

The [build](build.tar.gz) reached 898 of 1,019 modules including reused
compiles. The next module failed. No recursive check ran.

AguaLArenaNamePromotionMemoFrames failed on the guard in memoGrowAt.
Two diagnostic attempts simplifying the memo array projection timed
out at the 20-second diagnostic bound. Using the exact original array
expression avoids this conversion. Later trials exposed a tokenization
error and two missing imports. The final isolated trial compiled the
file with the same theorem statements. The full build must be retried.

The [diagnostics](diagnostics.tar.gz) retain the trial sources, logs and
receipts without copied object files. They give no kernel acceptance.
