(** Finite package facts for arbitrary source basis installation order. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax SourceBasisEnvironment SourceBasisStage SourceOrdinaryShape SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisFacts.
Module BS:=SourceBasisStage.
Module BE:=SourceBasisEnvironment.
Definition Loaded env kind:=forall ci,In ci(BS.declarations kind) ->Env_find env(ci_name ci)=Some ci.
Definition Absent env kind:=forall ci,In ci(BS.declarations kind) ->Env_find env(ci_name ci)=None.
Definition Whole env:=forall kind,Loaded env kind \/Absent env kind.
Theorem empty : Whole Env_empty.
Proof. intro kind;right;intros ci hin;reflexivity. Qed.
Theorem present : forall env,Whole env ->forall kind ci,
  In ci(BS.declarations kind) ->(exists actual,Env_find env(ci_name ci)=Some actual) ->Loaded env kind.
Proof.
  intros env hw kind ci hin[actual hf];destruct(hw kind)as[hl|ha];[exact hl|].
  rewrite(ha ci hin)in hf;discriminate.
Qed.
Theorem declarations_scoped : forall kind ci,In ci(BS.declarations kind) ->SourceScopes.ConstantScoped ci.
Proof.
  intros kind ci hi;destruct kind;cbn[BS.declarations BasisSyntax.natBasis]in hi;
    repeat(destruct hi as[<-|hi];[split;[repeat split;reflexivity|intros v h;discriminate]|]);contradiction.
Qed.
Theorem declarations_basis : forall kind ci,In ci(BS.declarations kind) ->Env_find BE.env(ci_name ci)=Some ci.
Proof.
  intros kind ci hi;destruct kind;cbn[BS.declarations BasisSyntax.natBasis]in hi;
    repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
Qed.
Theorem declarations_reserved : forall kind ci,In ci(BS.declarations kind) ->Name_mem(ci_name ci)reservedBasisNames=true.
Proof. intros kind ci hi;exact(BE.all_reserved _ _(declarations_basis kind ci hi)). Qed.
Theorem disjoint : forall k j ci cj,In ci(BS.declarations k) ->In cj(BS.declarations j) ->
  ci_name ci=ci_name cj ->k=j.
Proof.
  intros k j ci cj hi hj he;destruct k,j;try reflexivity;
    cbn[BS.declarations BasisSyntax.natBasis]in hi,hj;
    repeat(destruct hi as[<-|hi];[|]);try contradiction;
    repeat(destruct hj as[<-|hj];[|]);try contradiction;discriminate.
Qed.
Section Values.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed_value : forall env(m:EnvModel env)kind hp hf ci,
  In ci(BS.declarations kind) ->forall phi,
  em_cval(BS.installedModel C M H env m kind hp hf)(ci_name ci)phi=
    em_cval(@BE.model V C M H)(ci_name ci)phi.
Proof.
  intros env m kind hp hf ci hi phi;destruct kind;
    cbn[BS.declarations BS.Fresh BasisSyntax.natBasis]in hf,hi.
  - destruct hf as[h1[h2[h3 hn]]];repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
  - destruct hf as[h1[h2[h3[h4 hn]]]];repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
  - destruct hf as[h1[h2 hn]];repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
  - destruct hf as[h1[h2 hn]];repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
  - destruct hf as[h1[h2[h3[h4[h5 hn]]]]];repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
Qed.
End Values.
End SourceBasisFacts.
Print Assumptions SourceBasisFacts.installed_value.
