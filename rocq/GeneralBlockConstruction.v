(** A reviewable construction result for subsequent semantic table/rule
    installation. It retains the exact extracted constructor data and
    frozen former/constructor assignments, and the extension into the
    final environment. It is produced by the executed block theorem; it
    is not a premise offered in place of constructing an accepted block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail FormerCheckFacts AcceptedIndexBounds AcceptedMotiveRange
  FlatBlockAccess CurriedFormerInstall CurriedConstructorInstall SourceFlatPassWitness
  SourceModelExtension EnvironmentGrowth SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockConstruction.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(rawp:B.BlockShape)(q:BlockPass)(out:Env).
Record Result:Type:={
  context:NestCtx;
  holes:list Expr;
  outputs:list(list(list NestFieldKind*Expr));
  data:list(list FlatBlockAccessibility.CtorDatum);
  index_rows:list(list Level);
  source:SourceFlatPassWitness.Facts ops env rawp q context holes outputs data;
  indices:checkBlockIdxSorts ops(passEnv q)(passShape q)(combine(B.bs_members(passShape q))(passFormers q))=ret index_rows;
  first:EnvModel(passEnv q);
  middle:EnvModel(B.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q));
  final:EnvModel out;
  first_growth:EnvironmentGrowth.Grows env(em_cval old)(passEnv q)(em_cval first);
  middle_growth:EnvironmentGrowth.Grows(passEnv q)(em_cval first)
    (B.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))(em_cval middle);
  final_growth:SourceModelExtension.Holds(B.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))
    (em_cval middle)out(em_cval final);
  former_values:forall m name,nth_error(ctxNames context)m=Some name->forall phi,
    em_cval first name phi=CurriedFormerInstallation.curried C M H(em_cval old)env phi context
      (Level_eval phi(ctxSort context))(fun r=>Level_eval phi(AcceptedIndexBounds.level context index_rows r))
      (fun r=>FormerCheckFacts.indices(ctxNumParams context)(nth r(passFormers q)B.defaultCV))
      (fun r=>nth r data[])(fun _=>P.empty C M)(AcceptedMotiveRange.parameters(passFormers q)context m)m;
  constructor_values:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
    Env_find(B.consBlockCtors(ctxNumParams context)(passCtors q)(passEnv q))(cv_name cv)=Some(CICtor cv(ctxNumParams context)nf) /\
    forall phi,em_cval middle(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval first)(passEnv q)phi context
      (Level_eval phi(ctxSort context))(fun r=>Level_eval phi(AcceptedIndexBounds.level context index_rows r))
      (fun r=>FormerCheckFacts.indices(ctxNumParams context)(nth r(passFormers q)B.defaultCV))
      (fun r=>nth r data[])(fun _=>P.empty C M)(FormerCheckFacts.parameters(ctxNumParams context)cv)m j;
  infer_first:forall phi d e ty,opInfer ops(passEnv q)d e=ret ty->SourceClaims.Full(passEnv q)first phi d e ty;
  sort_first:forall phi d ty u,opEnsureSort ops(passEnv q)d ty=ret u->SourceClaims.Red(passEnv q)first phi d ty(ESort u);
  normal_first:forall phi d e nf,opWhnf ops(passEnv q)d e=ret nf->SourceClaims.Red(passEnv q)first phi d e nf;
  equal_first:forall phi d a b,opDefEq ops(passEnv q)d a b=ret true->SourceClaims.DefEq(passEnv q)first phi d a b
}.
End Construction.
End GeneralBlockConstruction.
