(** Projection of a constructor presentation in both universe regimes.
    At Prop the payload slot must itself be the proof point; no nonpoint
    assumption on the receiver or the selected field is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Semantics IndexedCtor
  TupleTower TaggedSum Omega ProjectionPoint.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProjectionInjection.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma projection:forall i x,SetTheory.field i x=TupleTowers.projS C M i x.
Proof. induction i;intros;cbn[SetTheory.field TupleTowers.projS];[reflexivity|apply IHi]. Qed.
Theorem field:forall w j xs i,i<length xs->(w=0->nth i xs pt=pt)->
  SetTheory.field(S i)(IndexedConstructors.injection C M w j xs)=nth i xs pt.
Proof.
  intros[|w]j xs i hi hz.
  - rewrite(hz eq_refl);exact(@field_pt V ST(@ProjectionPoint.from_core V C M H)(S i)).
  - change(SetTheory.field i(P.ssnd C M(P.kpair C(Ordinals.vnat C M j)(TupleTowers.mkTower C M(xs++[P.pt C M]))))=nth i xs pt).
    rewrite(P.ssnd_kpair M H),projection.
    apply(TupleTowers.projS_mkTower C M H).
    rewrite nth_error_app1 by exact hi;apply nth_error_nth';exact hi.
Qed.
End Projection.
End SourceProjectionInjection.
Print Assumptions SourceProjectionInjection.field.
