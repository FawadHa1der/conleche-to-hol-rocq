(** Construct exact named former and constructor models from an executed
    flat block pass. The datum table and all source-service premises are
    derived; the input contains only prior invariants and actual run facts.
    This is the constructor stage of the accepted block, before recursors
    and projection tables. Flatness and foundation metatheory are explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail FlatBlockAccess HoleAcc FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds
  CurriedFormerInstall CurriedConstructorInstall EnvironmentGrowth SourcePartialInvariant SourceResolveStored SourceConstructorStage
  SourceFlatPassWitness CoreKnot.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatPassModel.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Module W:=SourceFlatPassWitness.
Module S:=SourceConstructorStage.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0:Env)(model0:EnvModel env0).
Definition constructorEnv ctx q:=B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q).
Record Built q ctx indexRows(dss:list(list FlatBlockAccessibility.CtorDatum)):Type:={
  former_model:EnvModel(passEnv q);
  constructor_model:EnvModel(constructorEnv ctx q);
  former_growth:EnvironmentGrowth.Grows env0(em_cval model0)(passEnv q)(em_cval former_model);
  constructor_growth:EnvironmentGrowth.Grows(passEnv q)(em_cval former_model)(constructorEnv ctx q)(em_cval constructor_model);
  former_values:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
    em_cval former_model name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx(Level_eval phi(ctxSort ctx))
      (fun j=>Level_eval phi(AcceptedIndexBounds.level ctx indexRows j))
      (fun j=>FormerCheckFacts.indices(ctxNumParams ctx)(nth j(passFormers q)B.defaultCV))(fun j=>nth j dss[])
      (fun _=>P.empty C M)(AcceptedMotiveRange.parameters(passFormers q)ctx m)m;
  constructor_values:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
    Env_find(constructorEnv ctx q)(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
    em_cval constructor_model(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval former_model)(passEnv q)phi ctx
      (Level_eval phi(ctxSort ctx))(fun i=>Level_eval phi(AcceptedIndexBounds.level ctx indexRows i))
      (fun i=>FormerCheckFacts.indices(ctxNumParams ctx)(nth i(passFormers q)B.defaultCV))(fun i=>nth i dss[])
      (fun _=>P.empty C M)(FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j
}.
Variables(mode:CheckMode)(fuel:nat)(sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp:B.BlockShape).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Hypothesis old:SourcePartialInvariant.Holds C M H env0 model0.
Hypothesis old_stored:SourceResolveStored.Stored env0.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis shape:B.blockShape sourceNp sourceDecl=Some rawp.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Definition construct q ctx holes outs dss indexRows
  (facts:W.Facts ops env0 rawp q ctx holes outs dss)
  (hn:Name_nodup(B.memberNames rawp)=true)
  (hc:Name_nodup(map(fun ca=>cv_name(fst ca))(B.allCtors rawp))=true):Built q ctx indexRows dss.
Proof.
  pose proof(W.names_unique _ _ _ _ _ _ _ _ facts hn)as names.
  pose proof(W.constructors_unique _ _ _ _ _ _ _ _ facts hc)as constructors.
  set(hform:=W.formers _ _ _ _ _ _ _ _ facts).
  set(hctx:=W.context _ _ _ _ _ _ _ _ facts).
  set(m1:=S.model1 C M H env0(passEnv q)model0 mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows dss hform hctx names old verified).
  set(stage:=S.stage12 C M H env0(passEnv q)model0 mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows
    (passCtors q)outs dss(passSorts q)sourceNp sourceDecl shape hform hctx names constructors old verified
    (W.alignment _ _ _ _ _ _ _ _ facts)(W.groups _ _ _ _ _ _ _ _ facts)(W.absolute _ _ _ _ _ _ _ _ facts)
    old_stored OccChoice TupleExt TreeMeta).
  refine({|former_model:=m1;constructor_model:=projT1 stage|}).
  - exact(S.growth01 C M H env0(passEnv q)model0 mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows dss hform hctx names old verified).
  - exact(proj1(projT2 stage)).
  - exact(S.assignments C M H env0(passEnv q)model0 mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows dss hform hctx names old verified).
  - exact(proj2(projT2 stage)).
Defined.
Theorem pass:forall q indexRows,checkBlockPass ops env0 rawp(B.blockRawRec rawp)=ret q->nestKindsFlat(passKinds q)=true->
  Name_nodup(B.memberNames rawp)=true->Name_nodup(map(fun ca=>cv_name(fst ca))(B.allCtors rawp))=true->
  exists ctx holes outs dss,W.Facts ops env0 rawp q ctx holes outs dss /\inhabited(Built q ctx indexRows dss).
Proof.
  intros q indexRows hr hf hn hc;destruct(W.extract ops env0 rawp q hr hf)as[ctx[holes[outs[dss facts]]]].
  exists ctx,holes,outs,dss;split;[exact facts|constructor;exact(construct q ctx holes outs dss indexRows facts hn hc)].
Qed.
Theorem accepted:forall block out,checkBlock ops env0 block rawp=ret out->
  (forall q,checkBlockPass ops env0 rawp(B.blockRawRec rawp)=ret q->nestKindsFlat(passKinds q)=true)->
  exists q indexRows ctx holes outs dss,
    checkBlockPass ops env0 rawp(B.blockRawRec rawp)=ret q /\
    checkBlockIdxSorts ops(passEnv q)(passShape q)(combine(B.bs_members(passShape q))(passFormers q))=ret indexRows /\
    W.Facts ops env0 rawp q ctx holes outs dss /\inhabited(Built q ctx indexRows dss).
Proof.
  intros block out hr hf;destruct(checkBlock_run _ _ _ _ _ hr)as[hc[hn[q[hp ht]]]].
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexRows[recs[hi htail]]].
  destruct(pass q indexRows hp(hf q hp)hn hc)as[ctx[holes[outs[dss[hfacts hmodels]]]]].
  exists q,indexRows,ctx,holes,outs,dss;split;[exact hp|split;[exact hi|split;[exact hfacts|exact hmodels]]].
Qed.
End Models.
End SourceFlatPassModel.
Print Assumptions SourceFlatPassModel.accepted.
