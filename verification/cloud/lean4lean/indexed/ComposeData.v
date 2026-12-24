(** Bindings are stored newest first. Numeric references count from
    zero at the oldest entry, so appending a request preserves all
    earlier references. The score vector is in numeric order. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition word := list nat.
Definition graph := list word.
Definition below (n:nat) (w:word) := Forall (fun i=>i<n) w.
Fixpoint valid (gs:graph) :=
  match gs with []=>True | w::xs=>below (length xs) w /\ valid xs end.
Fixpoint pay (ds:list nat) (w:word) :=
  match w with []=>0 | j::u=>nth j ds 0+pay ds u end.
Fixpoint scores (gs:graph) :=
  match gs with []=>[] | w::xs=>let ds:=scores xs in ds++[S (pay ds w)] end.
Fixpoint size (gs:graph) :=
  match gs with []=>0 | w::xs=>S (length w+size xs) end.
Lemma scores_length gs : length (scores gs)=length gs.
Proof.
  induction gs;[reflexivity|]. cbn [scores length]. rewrite length_app,IHgs. cbn. lia.
Qed.
Lemma pay_app ds w v : pay ds (w++v)=pay ds w+pay ds v.
Proof. induction w;[reflexivity|cbn [List.app pay];lia]. Qed.
Lemma pay_cons ds i w : pay ds (i::w)=nth i ds 0+pay ds w.
Proof. reflexivity. Qed.

Print Assumptions scores_length.
Print Assumptions pay_app.
Print Assumptions pay_cons.
