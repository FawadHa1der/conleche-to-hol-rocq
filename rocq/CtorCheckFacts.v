(** Exact constructor acceptance facts: the returned member, parameter
    prefix and index count are recovered from the executed source guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorCheckFacts.
Import BlockInstallation.
Module B:=InductiveBlocks.
Lemma exprEq_sound:forall a b,exprEq a b=true->a=b.
Proof.
  induction a;intros b he;destruct b;cbn[exprEq]in he;try discriminate;
    repeat match type of he with andb _ _=true=>apply andb_true_iff in he as[he ?]end;
    repeat match goal with h:andb _ _=true |- _=>apply andb_true_iff in h as[? ?]end;
    try match goal with h:(_ =? _)=true |- _=>apply Nat.eqb_eq in h end;
    try match goal with h:Name_eqb _ _=true |- _=>apply Name_eqb_eq in h end;
    try match goal with h:Level_eqb _ _=true |- _=>apply Level_eqb_eq in h end;
    try match goal with h:B.levelListEq _ _=true |- _=>apply FormerReplacementReading.levelListEq_sound in h end;
    try solve[f_equal;auto].
  all: destruct l;cbn[exprEq]in he;try discriminate.
  all: destruct l0;cbn[exprEq]in he;try discriminate.
  - apply Nat.eqb_eq in he;subst;reflexivity.
  - apply list_nat_eqb_eq in he;subst;reflexivity.
Qed.
Lemma exprListEq_sound:forall xs ys,exprListEq xs ys=true->xs=ys.
Proof.
  induction xs;intros[|y ys]he;simpl in he;try discriminate;[reflexivity|].
  apply andb_true_iff in he as[ha hs];apply exprEq_sound in ha;subst y;f_equal;apply IHxs;exact hs.
Qed.
Lemma resid_guard:forall t lps np nf ni body,structCtorResidOk t lps np nf ni body=true ->
  getAppFn body=EConst t(map LParam lps) /\ length(getAppArgs body)=np+ni /\
  firstn np(getAppArgs body)=structPsAt nf np.
Proof.
  intros t lps np nf ni body he;unfold structCtorResidOk in he;apply andb_true_iff in he as[he hp];apply andb_true_iff in he as[hh hl].
  apply exprEq_sound in hh;apply Nat.eqb_eq in hl;apply exprListEq_sound in hp;auto.
Qed.
Definition CheckedReturn t lps np ni pfvs rest:=
  getAppFn rest=EConst t(map LParam lps) /\ firstn np(getAppArgs rest)=pfvs /\ length(getAppArgs rest)=np+ni.
Lemma open_guard:forall t lps np ni pfvs rest,
  (exprEq(getAppFn rest)(EConst t(map LParam lps)) && exprListEq(firstn np(getAppArgs rest))pfvs &&
    (length(getAppArgs rest)=?np+ni))=true ->CheckedReturn t lps np ni pfvs rest.
Proof.
  intros t lps np ni pfvs rest he;apply andb_true_iff in he as[he hl];apply andb_true_iff in he as[hh hp].
  apply exprEq_sound in hh;apply exprListEq_sound in hp;apply Nat.eqb_eq in hl;repeat split;assumption.
Qed.
Theorem checkSumCtor_return:forall ops env0 env t lps np ni sort prop large cv nf cvTa out sorts,
  checkSumCtor ops env0 env t lps np ni sort prop large cv nf cvTa=ret(out,sorts) ->
  out=cv /\ checkConstantVal ops env cv=ret tt /\
  exists bs body pfvs ptail tfvs ttail fvs rest,
    B.stripPis(np+nf)(cv_type cv)=Some(bs,body) /\
    getAppFn body=EConst t(map LParam lps) /\ length(getAppArgs body)=np+ni /\ firstn np(getAppArgs body)=structPsAt nf np /\
    openPisAtFvars np(cv_type cv)0=Some(pfvs,ptail) /\
    openPisAtFvars np(cv_type cvTa)0=Some(tfvs,ttail) /\
    checkStructDomsAt ops env 0 pfvs(map fvarTypeD tfvs)np=ret tt /\
    openPisAtFvars nf ptail np=Some(fvs,rest) /\ CheckedReturn t lps np ni pfvs rest /\
    forallb(fun x=>constsResolve env0(fvarTypeD x))fvs=true /\
    forallb(constsResolve env0)(skipn np(getAppArgs rest))=true /\
    checkStructFieldSortsI ops env prop large sort np fvs(skipn np(getAppArgs rest))nf=ret sorts.
Proof.
  intros ops env0 env t lps np ni sort prop large cv nf cvTa out sorts hr;unfold checkSumCtor in hr.
  apply bind_ok in hr as[[] [hc hr]];apply bind_ok in hr as[[bs body][hb hr]].
  apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[[pfvs ptail][hp hr]].
  apply bind_ok in hr as[[tfvs ttail][ht hr]];apply bind_ok in hr as[[] [hd hr]].
  apply bind_ok in hr as[[fvs rest][hx hr]];apply bind_ok in hr as[[] [ho hr]].
  apply bind_ok in hr as[[] [hf hr]];apply bind_ok in hr as[[] [hi hr]].
  apply bind_ok in hr as[us [hs hr]];inversion hr;subst out sorts.
  apply unwrap_ok in hb,hp,ht,hx;apply guard_ok in hg as[hg _];apply guard_ok in ho as[ho _].
  apply guard_ok in hf as[hf _];apply guard_ok in hi as[hi _].
  apply resid_guard in hg as[hhead[hlen hparams]];apply open_guard in ho;destruct ho as[hohead[hoparams holen]].
  split;[reflexivity|split;[exact hc|exists bs,body,pfvs,ptail,tfvs,ttail,fvs,rest;repeat split;assumption]].
Qed.
End ConstructorCheckFacts.
Print Assumptions ConstructorCheckFacts.checkSumCtor_return.
