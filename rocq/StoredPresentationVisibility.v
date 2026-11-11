(** Persistence of recorded LFP presentations under the actual semantic
    environment extension. Every operator component's constructor names
    are retained, including auxiliary components beyond the own members. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity StoredLfpDatum StoredLfpTransport StoredContainerCoverage
  StoredContainerGrowth SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredPresentationVisibility.
Module D:=StoredLfpDatum.
Module Pn:=StoredContainerCoverage.
Definition Visible{V}(env:Env)(datum:D.Data V):Prop:=
  (forall m,m<D.members datum->exists ci,Env_find env(D.member datum m)=Some ci) /\
  (forall c,c<D.width datum->forall j,j<D.constructorCount datum c->
    exists ci,Env_find env(D.constructorName datum c j)=Some ci).
Lemma own:forall V env ctx(datum:D.Data V),
  (forall n,BlockPositivity.ctxFind ctx n=Env_find env n)->D.width datum=D.members datum->
  Pn.BlockOk env ctx datum->Visible env datum.
Proof.
  intros V env ctx datum find width metadata;split.
  - intros m hm.
    destruct(Pn.constructors env ctx datum metadata m hm)as[np[entries[hc rest]]].
    destruct(Pn.container_find ctx(D.member datum m)np entries hc)as[cv[caps hf]].
    exists(CIInd cv caps);rewrite <-find;exact hf.
  - intros c hc j hj;rewrite width in hc.
    destruct(Pn.constructors env ctx datum metadata c hc)as[np[entries[found[hl look]]]].
    assert(hj':j<length entries)by(rewrite hl;exact hj).
    destruct(nth_error entries j)as[[cv nf]|]eqn:he.
    + exists(CICtor cv np nf);exact(look j cv nf he).
    + apply nth_error_None in he;lia.
Qed.
Section Persistence.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Recorded(env:Env)(cval:Name->(Name->nat)->V):Type:={
  presentations:Pn.Presentations C M H cval;
  visible:forall datum,In datum(Pn.blocks C M H cval presentations)->Visible env datum
}.
Definition empty(env:Env)(cval:Name->(Name->nat)->V):Recorded env cval.
Proof. refine({|presentations:=Pn.empty C M H cval|});intros datum impossible;contradiction. Defined.
Definition cons:forall env cval(datum:D.Data V),length(D.names datum)=D.members datum->
  D.Clause C M H datum cval->Visible env datum->Recorded env cval->Recorded env cval.
Proof.
  intros env cval datum hlen clause names old.
  unshelve refine({|presentations:={|Pn.blocks:=datum::Pn.blocks C M H cval(presentations env cval old)|}|}).
  - intros d[<-|hd];[exact hlen|exact(Pn.names_length C M H cval(presentations env cval old)d hd)].
  - intros d[<-|hd];[exact clause|exact(Pn.clauses C M H cval(presentations env cval old)d hd)].
  - intros d[<-|hd];[exact names|exact(visible env cval old d hd)].
Defined.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Lemma transport_clause:forall datum,Visible env datum->D.Clause C M H datum cval->D.Clause C M H datum nextval.
Proof.
  intros datum[hm hc]clause;apply(StoredLfpTransport.clause C M H datum cval nextval);[| |exact clause].
  - intros m hmb psi;destruct(hm m hmb)as[ci hf];exact(SourceModelExtension.leaf env cval next nextval extension _ ci hf psi).
  - intros c hcw j hj psi;destruct(hc c hcw j hj)as[ci hf];exact(SourceModelExtension.leaf env cval next nextval extension _ ci hf psi).
Qed.
Lemma transport_visible:forall datum:D.Data V,Visible env datum->Visible next datum.
Proof.
  intros datum[hm hc];split.
  - intros m hmb;destruct(hm m hmb)as[ci hf];exists ci;exact(SourceModelExtension.lookup env cval next nextval extension _ ci hf).
  - intros c hcw j hj;destruct(hc c hcw j hj)as[ci hf];exists ci;exact(SourceModelExtension.lookup env cval next nextval extension _ ci hf).
Qed.
Definition transport(old:Recorded env cval):Recorded next nextval.
Proof.
  unshelve refine({|presentations:={|Pn.blocks:=Pn.blocks C M H cval(presentations env cval old)|}|}).
  - exact(Pn.names_length C M H cval(presentations env cval old)).
  - intros datum hd;apply transport_clause;[exact(visible env cval old datum hd)|exact(Pn.clauses C M H cval(presentations env cval old)datum hd)].
  - intros datum hd;apply transport_visible;exact(visible env cval old datum hd).
Defined.
End Persistence.
End StoredPresentationVisibility.
Print Assumptions StoredPresentationVisibility.transport.
