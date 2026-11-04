(** Actual cached equality helpers: boolean shortcut, last-to-first
    constant-spine congruence, mixed Nat offsets and projection-head
    normalization. Cached universe comparisons retain their state effects. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall CoreLiterals CoreReduction CoreDefEq CoreKnot
  SourceFrame SourceConstants SourceReduction CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedLevels CachedSyntaxEffects CachedIotaLists CachedCoreStep.
Import ListNotations.
Unset Implicit Arguments.
Module CachedEqualityBasics.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant.
Definition boolTrueShortcutI r d a:CheckCM bool:=bindC(CachedCoreCalls.whnf r d a)(fun w=>retC(CoreDefEq.isBoolTrue w)).
Definition defeqSpineI r d a b:CheckCM bool:=match getAppFn a,getAppFn b with
  |EConst n us,EConst n' us'=>if Name_eqb n n'&&(length(getAppArgs a)=?length(getAppArgs b))then
    bindC(CachedLevels.isEquivListLM us us')(fun o=>match o with
      |Some true=>CachedIotaLists.defEqListI r d(rev(getAppArgs a))(rev(getAppArgs b))|_=>retC false end)
    else retC false|_,_=>retC false end.
Definition defeqOffsetI r d a b:CheckCM(option bool):=
  if CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b then retC(Some true)else
  if CoreDefEq.isLit a&&CoreDefEq.isLit b then retC None else
  match CoreDefEq.natPred a,CoreDefEq.natPred b with
  |Some x,Some y=>bindC(CachedCoreCalls.defeq r d x y)(fun ok=>retC(Some ok))|_,_=>retC None end.
Definition tryUnfoldProjAppI r d e:CheckCM(option Expr):=
  if CoreDefEq.headIsProj e then bindC(CachedCoreCalls.whnfCore r false d e)(fun e'=>
    retC(if eqExpr e' e then None else Some e'))else retC None.
Lemma predecessor_frame:forall d e x,Frame d e ->CoreDefEq.natPred e=Some x ->Frame d x.
Proof.
  intros d e x he hr;destruct e;try discriminate.
  - destruct e1;try discriminate;destruct l;try discriminate.
    cbn[CoreDefEq.natPred]in hr;destruct(Name_eqb n natSuccName);try discriminate.
    inversion hr;subst;apply SourceReduction.frame_app in he;exact(proj2 he).
  - destruct l;try discriminate;destruct n;try discriminate.
    inversion hr;subst;apply SourceConstants.closed_frame;reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem boolean:forall s d a v out,CSOK mode env s ->Frame d a ->boolTrueShortcutI r d a s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.boolTrueShortcut(CoreKnot.pureKnot mode fuel)env d a=ret v.
Proof.
  intros;unfold boolTrueShortcutI,bindC in H1;apply bind_ok in H1 as[[w post][hw hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedFramedCalls.normal mode env r calls s d a H H0 w out hw)as[ho[hf[f hp]]].
  split;[exact ho|exists f];unfold CoreDefEq.boolTrueShortcut;cbn[CachedInvariant.unaryCall]in hp;rewrite hp;reflexivity.
Qed.
Theorem spine:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->defeqSpineI r d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.defeqSpine(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold defeqSpineI in hr;unfold CoreDefEq.defeqSpine.
  destruct(getAppFn a);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(getAppFn b);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(Name_eqb n n0&&(length(getAppArgs a)=?length(getAppArgs b)));
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[o post][hl hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.equivalence_list l l0 mode env s o post hs hl)as[hp ho];rewrite <-ho.
  destruct o as[[]|];try(inversion hr;subst;split;[exact hp|exists 0;reflexivity]).
  eapply CachedIotaLists.list_comparison;[exact calls|exact hp| | |exact hr].
  - apply Forall_rev,CachedIotaLists.args_frame;exact ha.
  - apply Forall_rev,CachedIotaLists.args_frame;exact hb.
Qed.
Theorem offset:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->defeqOffsetI r d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.defeqOffset(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold defeqOffsetI in hr;unfold CoreDefEq.defeqOffset.
  destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  destruct(CoreDefEq.natPred a)as[x|]eqn:hpa;[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct(CoreDefEq.natPred b)as[y|]eqn:hpb;[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedFramedCalls.comparison mode env r calls s d x y hs(predecessor_frame d a x ha hpa)(predecessor_frame d b y hb hpb)ok out hc)as[ho[f hp]].
  split;[exact ho|exists f];cbn in hp;rewrite hp;reflexivity.
Qed.
Theorem projection:forall s d e v out,CSOK mode env s ->Frame d e ->tryUnfoldProjAppI r d e s=ret(v,out) ->
  CSOK mode env out /\(match v with Some term=>Frame d term|None=>True end) /\exists fuel,
    CoreDefEq.tryUnfoldProjApp(CoreKnot.pureKnot mode fuel)env d e=ret v.
Proof.
  intros s d e v out hs he hr;unfold tryUnfoldProjAppI in hr;unfold CoreDefEq.tryUnfoldProjApp.
  destruct(CoreDefEq.headIsProj e);[|inversion hr;subst;split;[exact hs|split;[exact I|exists 0;reflexivity]]].
  unfold bindC in hr;apply bind_ok in hr as[[w post][hc hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedCoreStep.core_call mode env r calls false s d e w out hs he hc)as[ho[hf[f hp]]].
  split;[exact ho|split;[destruct(eqExpr w e);[exact I|exact hf]|exists f;rewrite hp;reflexivity]].
Qed.
End Simulation.
End CachedEqualityBasics.
Print Assumptions CachedEqualityBasics.spine.
Print Assumptions CachedEqualityBasics.offset.
