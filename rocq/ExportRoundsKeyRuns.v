(** Actual source loops constructing compressed runs from chunk keys. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsKeys ExportRoundsPushRun.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsKeyRuns.
Definition one keys base k:=ExportRoundsRuns.mkRun(ExportRoundsKeys.keyOf keys k)(S(ExportRoundsKeys.keyOf keys k))(base+k).
Fixpoint idsFuel fuel keys base k acc:=match fuel with
 |0=>acc|S fuel=>if k<?ExportRoundsKeys.count keys then
   idsFuel fuel keys base(S k)(ExportRoundsPushRun.pushRun acc(one keys base k))else acc end.
Definition idsRuns keys base k acc:=idsFuel(ExportRoundsKeys.count keys-k)keys base k acc.
Definition keysRuns keys base acc:=if ExportRoundsKeys.count keys=?0 then acc else
 match ExportRoundsKeys.ids keys with
 |[]=>ExportRoundsPushRun.pushRun acc(ExportRoundsRuns.mkRun(ExportRoundsKeys.first keys)
    (ExportRoundsKeys.first keys+ExportRoundsKeys.count keys)base)
 |_=>idsRuns keys base 0 acc end.
Lemma fuel_irrelevant fuel1:forall fuel2 keys base k acc,ExportRoundsKeys.count keys-k<=fuel1->
 ExportRoundsKeys.count keys-k<=fuel2->idsFuel fuel1 keys base k acc=idsFuel fuel2 keys base k acc.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 keys base k acc Enough1 Enough2.
 - destruct fuel2;[reflexivity|];cbn[idsFuel];assert(Stop:(k<?ExportRoundsKeys.count keys)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2.
   + cbn[idsFuel];assert(Stop:(k<?ExportRoundsKeys.count keys)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[idsFuel];destruct(k<?ExportRoundsKeys.count keys)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply IH;lia.
Qed.
Theorem source keys base k acc:idsRuns keys base k acc=
 if k<?ExportRoundsKeys.count keys then idsRuns keys base(S k)(ExportRoundsPushRun.pushRun acc(one keys base k))else acc.
Proof.
 unfold idsRuns at 1;rewrite(fuel_irrelevant(ExportRoundsKeys.count keys-k)(S(ExportRoundsKeys.count keys-k))keys base k acc)by lia;cbn[idsFuel].
 destruct(k<?ExportRoundsKeys.count keys)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply fuel_irrelevant;lia.
Qed.
End ExportRoundsKeyRuns.
Print Assumptions ExportRoundsKeyRuns.source.
