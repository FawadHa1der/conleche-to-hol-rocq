(** Actual fixed-index cached entry points, including deferred prefix
    views, inherit primitive-foundation soundness from their accepted
    semantic prefix. Each record starts with the source empty CState. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall CoreReduction CoreKnot
  SourceIndex SourceIndexPrefix SourceCheckerSplit SourcePartialInvariant CachedState CachedInvariant CachedExecutable
  CachedCheckedAcceptance CachedIndexedValues.
Unset Implicit Arguments.
Module CachedIndexedAcceptance.
Import BlockInstallation.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem checked:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->forall fe,
  (forall n,SourceIndex.find fe n=Env_find env n)->(forall n,SourceIndex.findTable fe n=Env_findTable env n)->
  forall mode cv val out,verifiedChecks mode=true->CachedIndexedValues.run mode fe cv val=ret(tt,out)->
  CachedInvariant.CSOK mode env out /\forall phi rho,WellDenoted(em_cval m)env phi rho val /\
    interp(em_cval m)env phi rho val ∈ˢ interp(em_cval m)env phi rho(cv_type cv).
Proof.
  intros env m prefix fe lookup tables mode cv val out verified hr;unfold CachedIndexedValues.run in hr;
    rewrite(CachedIndexedValues.check_reference fe env lookup)in hr.
  exact(CachedCheckedAcceptance.checked C M H env m prefix fe lookup tables mode CoreKnot.checkFuel
    CachedState.empty cv val out verified(CachedInvariant.empty_state mode env)hr).
Qed.
Theorem deferred:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->forall fe,
  (forall n,SourceIndex.find fe n=Env_find env n)->(forall n,SourceIndex.findTable fe n=Env_findTable env n)->
  forall mode g out,verifiedChecks mode=true->
  CachedIndexedValues.header fe(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    CachedIndexedValues.valueGuards fe(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedIndexedValues.runGroup mode fe g=ret(tt,out)->
  CachedInvariant.CSOK mode env out /\forall phi rho,WellDenoted(em_cval m)env phi rho(SourceCheckerSplit.value g) /\
    interp(em_cval m)env phi rho(SourceCheckerSplit.value g) ∈ˢ interp(em_cval m)env phi rho(cv_type(SourceCheckerSplit.header g)).
Proof.
  intros env m prefix fe lookup tables mode g out verified hh hv hr;unfold CachedIndexedValues.runGroup in hr;
    rewrite(CachedIndexedValues.group_reference fe env lookup)in hr.
  rewrite(CachedIndexedValues.header_reference fe env lookup)in hh.
  assert(hv':SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt).
  { intro h;rewrite <-(CachedIndexedValues.guards_reference fe env lookup);exact(hv h). }
  exact(CachedCheckedAcceptance.deferred C M H env m prefix fe lookup tables mode CoreKnot.checkFuel
    CachedState.empty g out verified(CachedInvariant.empty_state mode env)hh hv' hr).
Qed.
Theorem false_rejected:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->forall fe,
  (forall n,SourceIndex.find fe n=Env_find env n)->(forall n,SourceIndex.findTable fe n=Env_findTable env n)->
  forall mode cv val,verifiedChecks mode=true->cv_type cv=EConst falseName nil->exists error,
    CachedIndexedValues.run mode fe cv val=inl error.
Proof.
  intros env m prefix fe lookup tables mode cv val verified ht;unfold CachedIndexedValues.run;
    rewrite(CachedIndexedValues.check_reference fe env lookup).
  exact(CachedCheckedAcceptance.false_rejected C M H env m prefix fe lookup tables mode CoreKnot.checkFuel
    CachedState.empty cv val verified(CachedInvariant.empty_state mode env)ht).
Qed.
Theorem prefix_group:forall global k,NoDup(map ci_name(env_consts global))->
  forall(m:EnvModel(SourceIndexPrefix.prefix global k)),SourcePartialInvariant.Holds C M H(SourceIndexPrefix.prefix global k)m->
  forall mode g out,verifiedChecks mode=true->
  CachedIndexedValues.header(SourceIndex.restrictTo(SourceIndex.make global)k)(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    CachedIndexedValues.valueGuards(SourceIndex.restrictTo(SourceIndex.make global)k)(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedIndexedValues.runGroup mode(SourceIndex.restrictTo(SourceIndex.make global)k)g=ret(tt,out)->
  forall phi rho,WellDenoted(em_cval m)(SourceIndexPrefix.prefix global k)phi rho(SourceCheckerSplit.value g) /\
    interp(em_cval m)(SourceIndexPrefix.prefix global k)phi rho(SourceCheckerSplit.value g) ∈ˢ
    interp(em_cval m)(SourceIndexPrefix.prefix global k)phi rho(cv_type(SourceCheckerSplit.header g)).
Proof.
  intros global k hn m hm mode g out verified hh hv hr.
  exact(proj2(deferred(SourceIndexPrefix.prefix global k)m hm(SourceIndex.restrictTo(SourceIndex.make global)k)
    (SourceIndexPrefix.find_prefix global hn k)(SourceIndexPrefix.table_prefix global hn k)mode g out verified hh hv hr)).
Qed.
End Foundation.
End CachedIndexedAcceptance.
Print Assumptions CachedIndexedAcceptance.false_rejected.
Print Assumptions CachedIndexedAcceptance.prefix_group.
