(** Model/Env/BlockLfp.lean: the recorded presentation consumed when an
    already installed family is used as a nested container. Member count
    and total operator width are distinct. Expressions are interpreted in
    a frozen environment/valuation, corresponding to the source's frozen
    Term readings. The record below is not a set-theoretic primitive or an
    acceptance axiom: installations must construct every clause.

    In particular, accessibility is recorded on the actual hole fit.
    Operator monotonicity and a closed tuple will be derived from that fit
    and the fibre equation, rather than added as independent premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access TupleTower HoleMono HoleFrame SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module StoredLfpDatum.
Record Data(V:Type):Type:={
  frozenEnv:Env;
  frozenValues:Name->(Name->nat)->V;
  names:list Name;
  members:nat;
  width:nat;
  level:(Name->nat)->nat;
  params:(Name->nat)->list Expr;
  ownParams:nat->(Name->nat)->list Expr;
  indexFields:nat->(Name->nat)->list Expr;
  indexLevel:nat->(Name->nat)->nat;
  operator:(Name->nat)->(nat->V)->(nat->V)->nat->V;
  injection:(Name->nat)->nat->nat->list V->V;
  constructorCount:nat->nat;
  constructorName:nat->nat->Name;
  fields:(Name->nat)->nat->nat->list Expr;
  resultIndices:(Name->nat)->nat->nat->list Expr
}.
Arguments frozenEnv {V} _.
Arguments frozenValues {V} _ _ _.
Arguments names {V} _.
Arguments members {V} _.
Arguments width {V} _.
Arguments level {V} _ _.
Arguments params {V} _ _.
Arguments ownParams {V} _ _ _.
Arguments indexFields {V} _ _ _.
Arguments indexLevel {V} _ _ _.
Arguments operator {V} _ _ _ _ _.
Arguments injection {V} _ _ _ _ _.
Arguments constructorCount {V} _ _.
Arguments constructorName {V} _ _ _.
Arguments fields {V} _ _ _ _.
Arguments resultIndices {V} _ _ _ _.
Definition member{V}(D:Data V)m:=nth m(names D)NAnon.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable D:Data V.
Local Abbreviation cv:=(frozenValues D).
Local Abbreviation env:=(frozenEnv D).
Definition indices psi rho c:=TupleTowers.towerSet C M(indexLevel D c psi)
  (TupleTowers.teleOfFields C M H cv env psi rho(indexFields D c psi)).
Definition carrier psi rho:=Tuples.lfpTuple C M(level D psi)(width D)(indices psi rho)(operator D psi rho).
Definition holeValue psi rho X m:=MemberHoleFrames.holeFam C M H cv env psi rho(indexFields D m psi)
  (fun vs=>P.app C M(X m)(TupleTowers.tupW C M(indexLevel D m psi)vs)).
Definition frame psi rho X:=HoleMonotonicity.consList(map(holeValue psi rho X)(seq 0(members D)))rho.
Definition Fits psi rho X t c j fs:=j<constructorCount D c /\
  HoleMonotonicity.SpineFit cv env psi(frame psi rho X)(fields D psi c j)fs /\
  forall l,l<length(indexFields D c psi)->exists e,nth_error(resultIndices D psi c j)l=Some e /\
    interp cv env psi(HoleMonotonicity.consList fs(frame psi rho X))e=TupleTowers.projS C M l t.
Definition FitAcc psi rho bound:=forall X,Tuples.InTupleSpace C M(level D psi)(width D)(indices psi rho)X->
  forall c,c<width D->forall t j fs,Fits psi rho X t c j fs->
  exists B(g:V->nat*(V*V)),Families.Subset C B bound /\
    (forall b,P.mem C b B->Accessibility.InTup C M(width D)(indices psi rho)X(g b)) /\
    forall X',Tuples.InTupleSpace C M(level D psi)(width D)(indices psi rho)X'->
      (forall b,P.mem C b B->Accessibility.InTup C M(width D)(indices psi rho)X'(g b))->Fits psi rho X' t c j fs.
Fixpoint FieldsOk w psi rho fs:Prop:=match fs with
  | []=>True
  | f::fs=>WellDenoted cv env psi rho f /\IsTy(interp cv env psi rho f) /\
    (w<>0->P.mem C(interp cv env psi rho f)(P.tg C M w)) /\
    forall x,P.mem C x(interp cv env psi rho f)->FieldsOk w psi(push x rho)fs
  end.
Definition IndexOk psi rho c:=FieldsOk(indexLevel D c psi)psi rho(indexFields D c psi) /\
  TupleTowers.BoundS C M(indexLevel D c psi)(TupleTowers.teleOfFields C M H cv env psi rho(indexFields D c psi)).
Definition ParameterSat psi rho:=Sat cv env psi(rev(params D psi))rho.
Definition ResultIndicesFit:=forall psi rho,ParameterSat psi rho->forall c,c<width D->forall j,j<constructorCount D c->forall fs,
  HoleMonotonicity.SpineFit cv env psi(frame psi rho(carrier psi rho))(fields D psi c j)fs->
  HoleMonotonicity.SpineFit cv env psi rho(indexFields D c psi)
    (map(interp cv env psi(HoleMonotonicity.consList fs(frame psi rho(carrier psi rho))))(resultIndices D psi c j)).
Record Clause(acval:Name->(Name->nat)->V):Prop:={
  members_first:members D<=width D;
  indices_graded:forall psi rho,ParameterSat psi rho->forall c,c<width D->IndexOk psi rho c;
  maps:forall psi rho,ParameterSat psi rho->Tuples.MapsTuple C M(level D psi)(width D)(indices psi rho)(operator D psi rho);
  fit_accessible:forall psi rho,ParameterSat psi rho->exists bound,
    (level D psi<>0->P.mem C bound(P.tg C M(level D psi))) /\FitAcc psi rho bound;
  fibre:forall psi rho,ParameterSat psi rho->forall X,
    Tuples.InTupleSpace C M(level D psi)(width D)(indices psi rho)X->forall c,c<width D->forall t,
    P.mem C t(indices psi rho c)->forall x,P.mem C x(P.app C M(operator D psi rho X c)t)<->
      exists j fs,Fits psi rho X t c j fs /\x=injection D psi c j fs;
  leaf:forall m,m<members D->forall psi rho ps is,
    HoleMonotonicity.SpineFit cv env psi rho(params D psi)ps->
    HoleMonotonicity.SpineFit cv env psi(HoleMonotonicity.consList ps rho)(indexFields D m psi)is->
    SpineModel.apps(acval(member D m)psi)(ps++is)=
      P.app C M(carrier psi(HoleMonotonicity.consList ps rho)m)(TupleTowers.tupW C M(indexLevel D m psi)is);
  injection_zero:forall psi,level D psi=0->forall c j fs,injection D psi c j fs=P.pt C M;
  injection_injective:forall psi,level D psi<>0->forall c,c<width D->forall j fs j' fs',
    j<constructorCount D c->j'<constructorCount D c->length fs=length(fields D psi c j)->
    length fs'=length(fields D psi c j')->injection D psi c j fs=injection D psi c j' fs'->j=j' /\fs=fs';
  constructor_value:forall c,c<width D->forall j psi rho ps fs t,
    HoleMonotonicity.SpineFit cv env psi rho(params D psi)ps->
    P.mem C t(indices psi(HoleMonotonicity.consList ps rho)c)->
    Fits psi(HoleMonotonicity.consList ps rho)(carrier psi(HoleMonotonicity.consList ps rho))t c j fs->
    SpineModel.apps(acval(constructorName D c j)psi)(ps++fs)=injection D psi c j fs;
  parameter_length:forall m,m<members D->forall psi,length(ownParams D m psi)=length(params D psi);
  parameter_sat:forall m,m<members D->forall psi rho,ParameterSat psi rho->Sat cv env psi(rev(ownParams D m psi))rho;
  parameter_sat_inv:forall m,m<members D->forall psi rho,Sat cv env psi(rev(ownParams D m psi))rho->ParameterSat psi rho;
  result_indices_fit:ResultIndicesFit;
  injection_nonpoint:forall psi,level D psi<>0->forall c j fs,injection D psi c j fs<>P.pt C M;
  injection_level_independent:forall psi psi',level D psi<>0->level D psi'<>0->forall c j fs,
    injection D psi c j fs=injection D psi' c j fs;
  fields_graded:forall psi rho,ParameterSat psi rho->level D psi<>0->forall X,
    Tuples.InTupleSpace C M(level D psi)(width D)(indices psi rho)X->forall c,c<width D->forall j,j<constructorCount D c->
    FieldsOk(level D psi)psi(frame psi rho X)(fields D psi c j)
}.
End Presentation.
End StoredLfpDatum.
