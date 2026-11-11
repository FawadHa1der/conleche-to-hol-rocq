(** The concrete indexed tuple operator recorded for a flat block.
    This shares its frozen expression readings and tagged payloads with
    the constructed inductive values. No operator law is assumed here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame IndexedCtor StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedDatum.
Module D:=StoredLfpDatum.
Module T:=TupleTowers.
Module HF:=MemberHoleFrames.
Module IC:=IndexedConstructors.
Section Datum.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(names:list Name)
  (level:(Name->nat)->nat)(indexLevel:nat->(Name->nat)->nat)
  (params:list Expr)(ownParams ids:nat->list Expr)
  (fields results:nat->list(list Expr))(ctorName:nat->nat->Name).
Definition indices psi rho c:=T.towerSet C M(indexLevel c psi)(T.teleOfFields C M H cval env psi rho(ids c)).
Definition holes psi rho X m:=HF.holeFam C M H cval env psi rho(ids m)
  (fun vs=>P.app C M(X m)(T.tupW C M(indexLevel m psi)vs)).
Definition frame psi rho X:=HoleMonotonicity.consList(map(holes psi rho X)(seq 0(length names)))rho.
Definition datum:D.Data V:={|
  D.frozenEnv:=env;D.frozenValues:=cval;D.names:=names;D.members:=length names;D.width:=length names;
  D.level:=level;D.params:=fun _=>params;D.ownParams:=fun c _=>ownParams c;D.indexFields:=fun c _=>ids c;D.indexLevel:=indexLevel;
  D.operator:=fun psi rho=>IC.operator C M H cval env psi(level psi)(fun c=>indexLevel c psi)
    (indices psi rho)(frame psi rho)fields results;
  D.injection:=fun psi c j fs=>IC.injection C M(level psi)j fs;
  D.constructorCount:=fun c=>length(fields c);D.constructorName:=ctorName;
  D.fields:=fun psi c j=>nth j(fields c)[];
  D.resultIndices:=fun psi c j=>nth j(results c)[]
|}.
Lemma frame_eq:forall psi rho X,D.frame C M H datum psi rho X=frame psi rho X.
Proof. intros;reflexivity. Qed.
Lemma indices_eq:forall psi rho,D.indices C M H datum psi rho=indices psi rho.
Proof. intros;reflexivity. Qed.
Lemma carrier_eq:forall psi rho,D.carrier C M H datum psi rho=
  IC.carrier C M H cval env psi(level psi)(length names)(fun c=>indexLevel c psi)
    (indices psi rho)(frame psi rho)fields results.
Proof. intros;reflexivity. Qed.
End Datum.
End StoredIndexedDatum.
Print Assumptions StoredIndexedDatum.carrier_eq.
