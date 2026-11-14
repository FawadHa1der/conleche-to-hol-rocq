(** A chunk's exact index lookup decomposes into its next singleton run and tail. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsKeys ExportRoundsKeysFind ExportRoundsKeysRep ExportRoundsPushRun ExportRoundsKeyRuns.
Import ListNotations ExportRoundsKeys.
Unset Implicit Arguments.
Module ExportRoundsKeyRanks.
Definition from keys base j k:=match idx keys j with
 |None=>None|Some slot=>if k<=?slot then Some(base+slot)else None end.
Theorem key_strict keys values a b:ExportRoundsKeysRep.Rep keys values->ExportRoundsKeysFind.Strict values->
 a<b->b<count keys->keyOf keys a<keyOf keys b.
Proof.
 intros[Count Shape]Strict Before Bound;rewrite !ExportRoundsKeysRep.key_of with(values:=values)by(auto;lia).
 apply Strict;lia.
Qed.
Lemma singleton key base j:ExportRoundsRuns.rank(ExportRoundsRuns.mkRun key(S key)base)j=
 if key=?j then Some base else None.
Proof.
 unfold ExportRoundsRuns.rank;cbn[ExportRoundsRuns.first ExportRoundsRuns.ending ExportRoundsRuns.rankStart].
 destruct(key=?j)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst j;assert(Inside:(key<?S key)=true)by(apply Nat.ltb_lt;lia).
   rewrite Nat.leb_refl,Inside,Nat.sub_diag,Nat.add_0_r;reflexivity.
 - apply Nat.eqb_neq in Equal;destruct((key<=?j)&&(j<?S key))eqn:Inside;[|reflexivity].
   apply Bool.andb_true_iff in Inside as[Low High];apply Nat.leb_le in Low;apply Nat.ltb_lt in High;exfalso;lia.
Qed.
Theorem step keys values base j k:ExportRoundsKeysRep.Rep keys values->ExportRoundsKeysFind.Strict values->k<count keys->
 ExportRoundsPushRun.orElse _ (ExportRoundsRuns.rank(ExportRoundsKeyRuns.one keys base k)j)(from keys base j(S k))=
 from keys base j k.
Proof.
 intros Rep Strict Bound;unfold ExportRoundsKeyRuns.one;rewrite singleton;unfold from.
 destruct(idx keys j)as[slot|]eqn:Found.
 - pose proof(ExportRoundsKeysRep.idx_sound keys j slot Found)as[Slot Key].
   destruct(Nat.eq_dec k slot)as[Equal|Different].
   + subst slot;rewrite Key,Nat.eqb_refl,Nat.leb_refl;reflexivity.
   + assert(DifferentKey:keyOf keys k<>j).
     {destruct(Nat.lt_ge_cases k slot).
      - pose proof(key_strict keys values k slot Rep Strict H Slot);lia.
      - pose proof(key_strict keys values slot k Rep Strict ltac:(lia)Bound);lia. }
     apply Nat.eqb_neq in DifferentKey;rewrite DifferentKey;unfold ExportRoundsPushRun.orElse.
     assert(Test:(S k<=?slot)=(k<=?slot)).
     {destruct(S k<=?slot)eqn:Next;destruct(k<=?slot)eqn:Here;try reflexivity;
       repeat match goal with H:(_<=? _)=true|-_=>apply Nat.leb_le in H
         |H:(_<=? _)=false|-_=>apply Nat.leb_gt in H end;exfalso;lia. }
     rewrite Test;reflexivity.
 - assert(DifferentKey:keyOf keys k<>j).
   {intro Equal;destruct Rep as[Count Shape].
    pose proof(ExportRoundsKeysRep.idx_at keys values k (conj Count Shape)Strict ltac:(lia))as At.
    rewrite<-(ExportRoundsKeysRep.key_of keys values k Shape ltac:(lia)),Equal,Found in At;discriminate. }
   apply Nat.eqb_neq in DifferentKey;rewrite DifferentKey;reflexivity.
Qed.
Theorem ended keys base j:from keys base j(count keys)=None.
Proof.
 unfold from;destruct(idx keys j)as[slot|]eqn:Found;[|reflexivity].
 pose proof(ExportRoundsKeysRep.idx_sound keys j slot Found)as[Bound Value].
 assert(Stop:(count keys<=?slot)=false)by(apply Nat.leb_gt;lia);rewrite Stop;reflexivity.
Qed.
End ExportRoundsKeyRanks.
Print Assumptions ExportRoundsKeyRanks.step.
