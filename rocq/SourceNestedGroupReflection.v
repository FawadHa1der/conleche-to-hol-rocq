(** The executed group-head inference types every generated group hole
    at every satisfying old ancestor context. This supplies semantic
    reflection of the whole extended context, without raw key support. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping FlatPosMono HoleMono Tuple
  SourceFrame SourceClaims SourceVariableBindings NestedPosDeriv NestedIndexSyntax NestedGroupValuation
  NestedSubstitutionReading StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredContainerGroup
  StoredNestedBindings StoredNestedHole SourceNestedFrameParameters SourceModelExtension
  SourceIndependentContextReflection NestedSourceBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedGroupReflection.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping NestedPositivity.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem extended:forall vars us ds grp lps fuel out,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  (forall m,m<StoredLfpDatum.members datum->exists cv caps,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps)->
  (forall psi,length(StoredLfpDatum.params datum psi)=length ds)->
  Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  opInfer(opsAt mode fuel)env(length vars)(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out->
  SourceIndependentContextReflection.Reflect env next cval nextval phi vars->
  SourceIndependentContextReflection.Reflect env next cval nextval phi(vars++grpHoles(length vars)grp).
Proof.
  intros vars us ds grp lps fuel out group common counts frames known inferred reflected.
  apply(SourceIndependentContextReflection.append env next cval nextval phi growth vars _ reflected).
  intros j h selected.
  assert(bound:j<length grp)by(rewrite <-NestedSourceBindings.holes_length with(hi:=length vars);apply nth_error_Some;rewrite selected;discriminate).
  destruct(nth_error grp j)as[p|]eqn:found;[|apply nth_error_None in found;lia].
  rewrite(NestedGroupValuation.hole_at(length vars)grp j p found)in selected;inversion selected;subst h.
  exists(snd p);split;[reflexivity|split].
  - exact(proj1(StoredNestedBindings.rows env cval ctx datum syntax lookup vars us ds grp group frames known p(nth_error_In _ _ found))).
  - intros rho sat.
    destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause signature syntax
      infer_calls defeq_calls eager_calls vars us ds grp lps fuel out group common counts frames known inferred rho sat)
      as[parameters arguments].
    destruct(StoredContainerGroup.members _ _ _ _ _ _ group p(nth_error_In _ _ found))as[m[member name]].
    destruct(common m member)as[cv[caps[entry levels]]].
    destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group p(nth_error_In _ _ found))as[ni run].
    destruct(NestedIndexSyntax.checked ctx(length vars)(mkNestKey(fst p)us ds)ni(snd p)run)
      as[cv'[caps'[s[entry'[arity[strip[instantiate rest]]]]]]].
    cbn[keyName keyLevels keyArgs]in entry',instantiate;rewrite lookup,name,entry in entry';inversion entry';subst cv' caps'.
    set(psi:=UniverseCompare.substFn phi lps us).
    set(params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho).
    pose proof(StoredNestedHole.specialized C M H env cval datum clause signature syntax m cv caps us ds(snd p)
      (length vars)phi rho rho(StoredLfpDatum.carrier C M H datum psi params)member entry instantiate frames
      (fun a inside=>proj1(Forall_forall _ _)arguments a inside))as typed.
    rewrite levels in typed;fold psi params in typed.
    assert(candidate:Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi params)(StoredLfpDatum.carrier C M H datum psi params))by(unfold StoredLfpDatum.carrier;exact(Tuples.lfpTuple_mem C M H _ _ _ _)).
    exact(proj1(proj2(typed(eq_sym(counts psi))parameters candidate))).
Qed.
End Group.
End SourceNestedGroupReflection.
Print Assumptions SourceNestedGroupReflection.extended.
