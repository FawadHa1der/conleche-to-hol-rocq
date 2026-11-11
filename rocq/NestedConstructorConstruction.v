(** Exact constructive interface for full nested constructor stages.
    The accepted source run produces this witness, including both models
    and their checker services. Auxiliary records remain in passTable;
    no flat-kind or own-class restriction is imposed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds AcceptedMotiveRange
  HoleAcc EnvironmentGrowth SourceKnot SourceSignedFoundation NestedRootData NestedSemanticData NestedPassFacts
  CurriedFormerInstall CurriedConstructorInstall AcceptedNestedConstructors.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorConstruction.
Import BlockInstallation BlockPositivity UniformBlockInstall CoreKnot.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(opsAt mode fuel).
Record Result:Type:={
  context:NestCtx;
  holes:list Expr;
  data:list(list NestedRootData.Datum);
  index_rows:list(list Level);
  accepted_run:checkBlock ops env decl raw=ret out;
  pass:checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q;
  tail:checkBlockTail ops decl q=ret out;
  source:NestedPassFacts.Facts ops env raw q context holes data;
  indices:checkBlockIdxSorts ops(passEnv q)(passShape q)
    (combine(InductiveBlocks.bs_members(passShape q))(passFormers q))=ret index_rows;
  first:EnvModel(passEnv q);
  middle:EnvModel(InductiveBlocks.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q));
  first_growth:EnvironmentGrowth.Grows env(em_cval old)(passEnv q)(em_cval first);
  middle_growth:EnvironmentGrowth.Grows(passEnv q)(em_cval first)
    (InductiveBlocks.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))(em_cval middle);
  first_calls:forall phi md f,verifiedChecks md=true->SourceKnot.Sound(passEnv q)first phi(pureKnot md f);
  middle_calls:forall phi md f,verifiedChecks md=true->SourceKnot.Sound
    (InductiveBlocks.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))middle phi(pureKnot md f);
  former_values:forall m name,nth_error(ctxNames context)m=Some name->forall phi,
    em_cval first name phi=CurriedFormerInstallation.curried C M H(em_cval old)env phi context
      (Level_eval phi(ctxSort context))(fun r=>Level_eval phi(AcceptedIndexBounds.level context index_rows r))
      (fun r=>FormerCheckFacts.indices(ctxNumParams context)(nth r(passFormers q)InductiveBlocks.defaultCV))
      (NestedSemanticData.table data)(fun _=>P.empty C M)(AcceptedMotiveRange.parameters(passFormers q)context m)m;
  constructor_values:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
    Env_find(InductiveBlocks.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))(cv_name cv)=Some(CICtor cv(ctxNumParams context)nf)/\
    forall phi,em_cval middle(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval first)(passEnv q)phi context
      (Level_eval phi(ctxSort context))(fun r=>Level_eval phi(AcceptedIndexBounds.level context index_rows r))
      (fun r=>FormerCheckFacts.indices(ctxNumParams context)(nth r(passFormers q)InductiveBlocks.defaultCV))
      (NestedSemanticData.table data)(fun _=>P.empty C M)(FormerCheckFacts.parameters(ctxNumParams context)cv)m j
}.
End Construction.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)(mode:CheckMode)(fuel np:nat)
  (decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(out:Env).
Hypothesis shape:InductiveBlocks.blockShape np decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock(opsAt mode fuel)env decl raw=ret out.
Theorem constructed:forall q,checkBlockPass(opsAt mode fuel)env raw(InductiveBlocks.blockRawRec raw)=ret q->
  exists result:Result C M H env old mode fuel decl raw q out,True.
Proof.
  intros q run.
  destruct(AcceptedNestedConstructors.checked C M H TupleExt TreeMeta OccChoice env old prior mode fuel np decl raw
    shape verified out accepted)as[q'[ctx[holes[data[rows[pass[tail[indices[facts models]]]]]]]]].
  rewrite run in pass;inversion pass;subst q'.
  destruct models as[first[middle[growth1[growth2[calls1[calls2[formers constructors]]]]]]].
  unshelve eexists.
  - refine{|context:=ctx;holes:=holes;data:=data;index_rows:=rows;accepted_run:=accepted;pass:=run;tail:=tail;source:=facts;indices:=indices;
      first:=first;middle:=middle;first_growth:=growth1;middle_growth:=growth2;first_calls:=calls1;middle_calls:=calls2;
      former_values:=formers;constructor_values:=constructors|}.
  - exact I.
Qed.
End Accepted.
End NestedConstructorConstruction.
Print Assumptions NestedConstructorConstruction.constructed.
