(** Check an extracted sequence using binary ABI values. The soundness
    lemma returns the exact relation consumed by the execution proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64SetupStoreSequence
  AguaLAbiStores AguaLAbiBinaryValues.
Import ListNotations X64Words X64 X64SetupStoreBytes X64SetupStoreSequence
  AguaLAbiStores AguaLAbiBinaryValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64SetupStoreCheck.

Definition checkPrefix pre bv :=
  match pre, bv with
  | Direct src, BinaryReg r => if reg_eq_dec (sourceReg src) r then true else false
  | Literal lit, BinaryImm w => eqb (W (literalZ lit)) w
  | Relative lit, BinaryAddr a => Z.eqb (literalZ lit) a
  | _, _ => false
  end.

Fixpoint checkGroups off groups values :=
  match groups, values with
  | [], [] => true
  | g::tail, v::rest =>
      Z.eqb (dispZ (disp g)) off && checkPrefix (prefix g) v &&
        checkGroups (off+8) tail rest
  | _, _ => false
  end.

Lemma prefix_sound pre v : checkPrefix pre (liftSetup v)=true -> PrefixMatches pre v.
Proof.
  destruct pre as [src|lit|lit], v as [r|w|a];
    cbn [checkPrefix liftSetup PrefixMatches]; try discriminate.
  - destruct (reg_eq_dec (sourceReg src) r); congruence.
  - intro H. now apply X64Words.eqb_spec in H.
  - intro H. apply Z.eqb_eq in H. now rewrite H.
Qed.

Theorem groups_sound off groups vs :
  checkGroups (Z.of_nat off) groups (map liftSetup vs)=true ->
  SequenceMatches off groups vs.
Proof.
  revert off vs. induction groups as [|g tail IH]; intros off [|v rest] Test;
    cbn [checkGroups map] in Test; try discriminate.
  - exact I.
  - apply andb_true_iff in Test as [First More].
    apply andb_true_iff in First as [Offset Value].
    cbn [SequenceMatches]. split.
    + split; [now apply Z.eqb_eq|now apply prefix_sound].
    + apply IH. rewrite Nat2Z.inj_add. exact More.
Qed.

End X64SetupStoreCheck.
Print Assumptions X64SetupStoreCheck.groups_sound.
