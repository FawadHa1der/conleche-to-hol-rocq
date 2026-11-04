(** Exact pure install/check halves from Kernel/CheckerSplit.lean.
    Reassembly reuses deterministic type-inference results, including the
    theorem's proposition check and deferred value guards. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall LevelCompare SourceValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckerSplit.
Import BlockInstallation.
Inductive ValueKind:=DefinitionValue|TheoremValue|OpaqueValue.
Record ValueGroup:=mkValueGroup{kind:ValueKind;header:ConstantVal;value:Expr}.
Definition installHeader env cv : Result unit:=
  guard(negb(isSome(Env_find env(cv_name cv))))Invalid DuplicateName;;
  guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName;;
  guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels;;
  guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable;;
  guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable;;
  guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel;;
  guard(constsResolve env(cv_type cv))(unresolvedConstsKind env(cv_type cv))UnresolvedConstant.
Definition installValueGuards env cv val : Result unit:=
  guard(looseBVarsBounded 0 val)Invalid LooseVariable;;
  guard(negb(hasFvar val))Invalid FreeVariable;;
  guard(allLevelParamsDefined(cv_lparams cv)val)Invalid UndeclaredLevel;;
  guard(constsResolve env val)(unresolvedConstsKind env val)UnresolvedConstant.
Definition typeCheck ops env cv : Result unit:=
  st<-opInfer ops env 0(cv_type cv);;opEnsureSort ops env 0 st;;ret tt.
Definition valueCheck ops env cv val : Result unit:=
  vt<-opInfer ops env 0 val;;ok<-opDefEq ops env 0 vt(cv_type cv);;
  guard ok Invalid CoreReductionUnsupported.
Definition theoremGuards env cv val u : Result unit:=
  ok<-liftFueled UniverseMismatch(UniverseCompare.isEquiv u LZero);;
  guard ok Invalid UniverseMismatch;;installValueGuards env cv val.
Definition checkValueGroup ops env g : Result unit:=
  st<-opInfer ops env 0(cv_type(header g));;u<-opEnsureSort ops env 0 st;;
  (match kind g with TheoremValue=>theoremGuards env(header g)(value g)u|_=>ret tt end);;
  valueCheck ops env(header g)(value g).
Lemma bind_assoc : forall A B D(r:Result A)(f:A->Result B)(g:B->Result D),
  bind(bind r f)g=bind r(fun x=>bind(f x)g).
Proof. intros A B D[e|a]f g;reflexivity. Qed.
Lemma guard_unit : forall A b k s(f:unit->Result A),
  bind(guard b k s)f=bind(guard b k s)(fun _=>f tt).
Proof. intros A[]k s f;reflexivity. Qed.
Theorem constant_split : forall ops env cv,
  checkConstantVal ops env cv=(installHeader env cv;;typeCheck ops env cv).
Proof.
  intros ops env cv;unfold checkConstantVal,installHeader,typeCheck;rewrite !bind_assoc;reflexivity.
Qed.
Theorem value_split : forall ops env cv val,
  SourceValues.checkValue ops env cv val=(installValueGuards env cv val;;valueCheck ops env cv val).
Proof.
  intros ops env cv val;unfold SourceValues.checkValue,installValueGuards,valueCheck;rewrite !bind_assoc;reflexivity.
Qed.
Theorem theorem_split : forall ops env cv val,
  SourceValues.checkThmVal ops env cv val=
  (checkValueGroup ops env(mkValueGroup TheoremValue cv val);;
    ret(mkEnv(CIThm cv::env_consts env)(env_tables env))).
Proof.
  intros ops env cv val;unfold SourceValues.checkThmVal,checkValueGroup;cbn[header kind value].
  rewrite value_split;unfold theoremGuards,valueCheck.
  destruct(opInfer ops env 0(cv_type cv))as[er|st];cbn[bind];[reflexivity|].
  destruct(opEnsureSort ops env 0 st)as[er|u];cbn[bind];[reflexivity|].
  destruct(liftFueled UniverseMismatch(UniverseCompare.isEquiv u LZero))as[er|ok];cbn[bind];[reflexivity|].
  destruct ok;cbn[guard bind];[|reflexivity].
  destruct(installValueGuards env cv val)as[er|[]];cbn[bind];[reflexivity|].
  destruct(opInfer ops env 0 val)as[er|vt];cbn[bind];[reflexivity|].
  destruct(opDefEq ops env 0 vt(cv_type cv))as[er|ok];cbn[bind];[reflexivity|].
  destruct ok;reflexivity.
Qed.
Theorem reassemble : forall ops env g,
  installHeader env(header g)=ret tt ->
  (kind g<>TheoremValue ->installValueGuards env(header g)(value g)=ret tt) ->
  checkValueGroup ops env g=ret tt ->
  checkConstantVal ops env(header g)=ret tt /\SourceValues.checkValue ops env(header g)(value g)=ret tt.
Proof.
  intros ops env g hh hv hr;unfold checkValueGroup in hr.
  apply bind_ok in hr as[st[hi hr]];apply bind_ok in hr as[u[hs hr]].
  apply bind_ok in hr as[[][hg hval]];split.
  - rewrite constant_split,hh;cbn[bind ret];unfold typeCheck;rewrite hi;cbn[bind ret];rewrite hs;reflexivity.
  - rewrite value_split.
    assert(hguard:installValueGuards env(header g)(value g)=ret tt).
    { destruct(kind g)eqn:hk;try(apply hv;discriminate).
      unfold theoremGuards in hg;apply bind_ok in hg as[ok[hu hg]];apply bind_ok in hg as[[][hp hg]];exact hg. }
    rewrite hguard;exact hval.
Qed.
End SourceCheckerSplit.
Print Assumptions SourceCheckerSplit.theorem_split.
Print Assumptions SourceCheckerSplit.reassemble.
