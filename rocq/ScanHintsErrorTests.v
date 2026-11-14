(** Exact source error suffixes include the opening key quote in hints.
    Parenthesizing the as-pattern is necessary in Rocq to bind the whole list. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Example hints_unknown_key_keeps_quote :
  Scan.naiveHints [123;34;120;34;58;48;125]=err badHints [34;120;34;58;48;125].
Proof. vm_compute;reflexivity. Qed.
Example hints_missing_colon_keeps_quote :
  Scan.naiveHints [123;34;114;101;103;117;108;97;114;34;48;125]=
    err expectedColon [34;114;101;103;117;108;97;114;34;48;125].
Proof. vm_compute;reflexivity. Qed.
Example hints_unclosed_key_keeps_quote :
  Scan.naiveHints [123;32;34;114;101;103]=err badHints [34;114;101;103].
Proof. vm_compute;reflexivity. Qed.
