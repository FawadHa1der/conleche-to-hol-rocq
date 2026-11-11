(** Ordinary and active-hole accessibility branches, with exact source
    type reduction and retained-output bound invariance. No global type
    normalization reading is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping HoleMono HoleAcc FlatPosMono FlatPosAcc SourceFrame SourceClaims
  SourceFramedReading SourceVariableBindings SourceOpenBindings ParameterContextBridge SourceFlatAccessibility
  NestedMonoMotive NestedAccMotive.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldAcc.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem reduced:forall prog d e wt nf,opWhnf ops env d e=ret wt->
  NestedAccMotive.Field C M H env model phi ctx w prog d wt nf->NestedAccMotive.Field C M H env model phi ctx w prog d e nf.
Proof.
  intros prog d e wt nf run next vars size bound known q r depth frame typed satisfied free symmetric left.
  assert(on:SourceFramedReading.On env model phi r d e).
  { exact(conj(proj1 typed)(fun rho rho' rel=>
      conj(ex_intro _ (SourceVariableBindings.ContextOf vars)(conj typed(proj1(satisfied rho rho' rel))))
      (ex_intro _ (SourceVariableBindings.ContextOf vars)(conj typed(proj2(satisfied rho rho' rel)))))). }
  destruct(next vars size bound
    (SourceVariableBindings.known_sub vars e wt(proj1(proj2(normal d e wt run(proj1 typed))))known)
    q r depth frame(proj1(SourceFramedReading.framed_normal env model phi _ d e wt typed(normal d e wt run)))
    satisfied free symmetric left)as[point[A[access[small invariant]]]].
  split.
  - intro positive;exact(SourceFlatAccessibility.whnf_pt C M H env model phi ops normal d e wt r on run(point positive)).
  - exists A;split;[|exact(conj small invariant)].
    exact(SourceFlatAccessibility.whnf_acc C M H env model phi ops normal d e wt w q r A on run access).
Qed.
Theorem absent:forall prog d e,nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e=false->
  NestedAccMotive.Field C M H env model phi ctx w prog d e e.
Proof.
  intros prog d e no_occ vars size bound known q r depth frame typed satisfied free symmetric left.
  assert(constant:HoleMonotonicity.ConstOn cval env phi r(readAt d e)).
  { exact(FlatPositivityAcc.accNoOccurrence_const C M H cval env phi ctx prog d q r e frame
      (SourceFramedReading.scope d e(proj1 typed))no_occ). }
  split;[intro positive;apply HoleAccessibility.constOn_ptOn;exact constant|].
  exists(fun _=>P.empty C M);split;[apply HoleAccessibility.constOn_acc;exact constant|split].
  - intros rho positive;apply(Families.empty_mem_tg C M H).
  - intros ignored missing rho rho' parameters agree;reflexivity.
Qed.
Theorem constant:forall prog d e wt,opWhnf ops env d e=ret wt->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))wt=false->
  NestedAccMotive.Field C M H env model phi ctx w prog d e
    (if nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e then wt else e).
Proof.
  intros prog d e wt run no_occ;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:occur.
  - apply(reduced prog d e wt wt run);apply absent;exact no_occ.
  - apply absent;exact occur.
Qed.
Theorem hole:forall prog d e wt i ty key,
  opWhnf ops env d e=ret wt->getAppFn wt=EFVar i ty->nestHoleAt ctx prog i=Some key->
  length(getAppArgs wt)=nestArity ctx(keyName(holeKey key))-length(keyArgs(holeKey key))->
  (forall a,In a(getAppArgs wt)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  NestedAccMotive.Field C M H env model phi ctx w prog d e wt.
Proof.
  intros prog d e wt i ty key run head found count no_occ;apply(reduced prog d e wt wt run).
  intros vars size bound known q r depth frame typed satisfied free symmetric left.
  assert(admissible:q(d-1-i)(length(map(readAt d)(getAppArgs wt)))).
  { rewrite length_map,count;exact(proj2 frame i key found). }
  assert(arguments:Forall(HoleMonotonicity.ConstOn cval env phi r)(map(readAt d)(getAppArgs wt))).
  { apply Forall_forall;intros a member;apply in_map_iff in member as[b[<- member]].
    apply(FlatPositivityAcc.accNoOccurrence_const C M H cval env phi ctx prog d q r b frame).
    - exact(proj1(Forall_forall _ _)(FlatPositivityMono.appArgs_scoped wt d(SourceFramedReading.scope d wt(proj1 typed)))b member).
    - exact(no_occ b member). }
  split.
  - intro positive;rewrite(FlatPositivityMono.readAt_appFn wt d),head;cbn[readAt closeN].
    apply(HoleAccessibility.ptOn_holeApp C M H cval env phi q);[apply free;exact positive|exact admissible].
  - exists(fun _=>P.unit C M);split.
    + rewrite(FlatPositivityMono.readAt_appFn wt d),head;cbn[readAt closeN].
      apply(HoleAccessibility.accOn_holeApp C M H cval env phi);assumption.
    + split.
      * intros rho positive;apply(P.tg_sing_mem M H);[apply(P.tg_positive M H);exact positive|apply(HoleAccessibility.small_pt C M H);exact positive].
      * intros ignored missing rho rho' parameters agree;reflexivity.
Qed.
End Fields.
End NestedFieldAcc.
Print Assumptions NestedFieldAcc.hole.
