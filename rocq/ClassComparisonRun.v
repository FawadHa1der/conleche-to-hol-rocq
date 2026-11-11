(** Invert the actual per-component class comparison. Every retained
    pair carries its source scope guards and either exact syntax or the
    two inference calls followed by the executed definitional equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck CtorCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassComparisonRun.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck.
Definition Pair ops env d absM pfvs a b:=
  bvarBound a=0 /\bvarBound b=0 /\fvarRange a<=length pfvs /\fvarRange b<=length pfvs /\
  (absM(targetCanonParams pfvs a)=absM(targetCanonParams pfvs b) \/exists ta tb,
    opInfer ops env d(absM(targetCanonParams pfvs a))=ret ta /\
    opInfer ops env d(absM(targetCanonParams pfvs b))=ret tb /\
    opDefEq ops env d(absM(targetCanonParams pfvs a))(absM(targetCanonParams pfvs b))=ret true).
Theorem pairs:forall ops env d absM pfvs xs ys,targetParamsDefEq ops env d absM pfvs xs ys=ret true->
  Forall2(Pair ops env d absM pfvs)xs ys.
Proof.
  intros ops env d absM pfvs xs;induction xs as[|a xs ih];intros[|b ys]run;cbn[targetParamsDefEq]in run;try discriminate;[constructor|].
  destruct((bvarBound a=?0)&&(bvarBound b=?0)&&(fvarRange a<=?length pfvs)&&(fvarRange b<=?length pfvs))eqn:guarded;
    [|discriminate].
  apply andb_true_iff in guarded as[g rangeb];apply andb_true_iff in g as[g rangea];apply andb_true_iff in g as[closeda closedb].
  apply Nat.eqb_eq in closeda,closedb;apply Nat.leb_le in rangea,rangeb.
  destruct(exprEq(absM(targetCanonParams pfvs a))(absM(targetCanonParams pfvs b)))eqn:equal.
  - constructor;[repeat split;try assumption;left;apply ConstructorCheckFacts.exprEq_sound;exact equal|exact(ih ys run)].
  - apply bind_ok in run as[ta[ia run]];apply bind_ok in run as[tb[ib run]];apply bind_ok in run as[ok[eq run]].
    destruct ok;[|discriminate];constructor;[repeat split;try assumption;right;exists ta,tb;auto|exact(ih ys run)].
Qed.
Theorem class_pairs:forall ops env p tys pfvs us ds vs es,
  targetClassMatch ops env p tys pfvs us ds vs es=ret true->
  Forall2(Pair ops env(length pfvs+length tys)
    (targetAbs(InductiveBlocks.memberNames p)(map LParam(InductiveBlocks.blockLps p))(targetHoles tys(length pfvs)))pfvs)ds es.
Proof.
  intros ops env p tys pfvs us ds vs es run;unfold targetClassMatch in run.
  destruct(UniverseCompare.isEquivList us vs)as[[|]|];try discriminate;apply pairs;exact run.
Qed.
Theorem canonical_close:forall pfvs,
  (forall i x,nth_error pfvs i=Some x->exists ty,x=EFVar i ty)->forall e,
  fvarRange e<=length pfvs->forall d k,closeN d k(targetCanonParams pfvs e)=closeN d k e.
Proof.
  intros pfvs variables e;induction e;intros range d k;cbn[targetCanonParams replaceFVars closeN];try reflexivity.
  - destruct(nth_error pfvs n)as[x|]eqn:found.
    + destruct(variables n x found)as[ty ->];reflexivity.
    + reflexivity.
  - rewrite IHe1,IHe2 by(cbn[fvarRange]in range;lia);reflexivity.
  - rewrite IHe1,IHe2 by(cbn[fvarRange]in range;lia);reflexivity.
  - rewrite IHe1,IHe2 by(cbn[fvarRange]in range;lia);reflexivity.
  - rewrite IHe1,IHe2,IHe3 by(cbn[fvarRange]in range;lia);reflexivity.
  - rewrite IHe by exact range;reflexivity.
Qed.
End ClassComparisonRun.
Print Assumptions ClassComparisonRun.class_pairs.
Print Assumptions ClassComparisonRun.canonical_close.
