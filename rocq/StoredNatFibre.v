(** BasisLfp.lean's actual Nat hole operator: zero and successors of the
    input fibre, without an extra membership-in-omega condition. Its strict
    universe bound and least closed set follow from the primitive laws. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive CoreBridge Family Omega.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNatFibre.
Section Fibre.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Definition fibre(S:V):V:=P.union C(P.pair C(P.sing C(P.empty C M))(P.image C(Ordinals.vsucc C)S)).
Lemma member:forall S x,P.mem C x(fibre S)<->x=P.empty C M \/exists n,P.mem C n S /\x=Ordinals.vsucc C n.
Proof.
  intros S x;unfold fibre;rewrite(P.union_spec H);split.
  - intros[y[hy hx]];apply(P.pair_spec H)in hy as [-> | ->].
    + left;exact(proj1(P.mem_sing H _ _)hx).
    + right;exact(proj1(P.image_spec H _ _ _)hx).
  - intros[->|[n[hn ->]]].
    + exists(P.sing C(P.empty C M));split;[apply(P.pair_spec H);left;reflexivity|apply(P.mem_sing H);reflexivity].
    + exists(P.image C(Ordinals.vsucc C)S);split;[apply(P.pair_spec H);right;reflexivity|].
      apply(P.image_spec H);exists n;auto.
Qed.
Lemma zero:forall S,P.mem C(P.empty C M)(fibre S).
Proof. intro;apply member;left;reflexivity. Qed.
Lemma successor_injective:forall n m,Ordinals.vsucc C n=Ordinals.vsucc C m->n=m.
Proof.
  intros n m he.
  pose proof(@Ordinals.self_mem_vsucc V C H n)as hn;rewrite he in hn.
  pose proof(@Ordinals.self_mem_vsucc V C H m)as hm;rewrite <-he in hm.
  apply(@Ordinals.mem_vsucc V C H)in hn as[hn|hn];[|exact hn].
  apply(@Ordinals.mem_vsucc V C H)in hm as[hm|hm];[exfalso;exact(P.no_two_cycle H n m hn hm)|symmetry;exact hm].
Qed.
Lemma successor_nonpoint:forall n,Ordinals.vsucc C n<>P.pt C M.
Proof.
  intros n he;pose proof(@Ordinals.self_mem_vsucc V C H n)as hn;rewrite he in hn.
  apply(P.mem_pt M H)in hn;subst n.
  assert(hzero:P.mem C(P.empty C M)(Ordinals.vsucc C(P.ptTag C M))).
  { apply(@Ordinals.mem_vsucc V C H);left;exact(P.empty_mem_tag M H). }
  rewrite he in hzero;apply(P.mem_pt M H)in hzero.
  pose proof(P.empty_mem_tag M H)as ht;rewrite <-hzero in ht;exact(P.not_mem_empty M H _ ht).
Qed.
Lemma strict:forall S,Families.Strict C M(fibre S).
Proof.
  intro S;split.
  - intro he;pose proof(zero S)as hz;rewrite he in hz;apply(P.mem_pt M H)in hz.
    pose proof(P.empty_mem_tag M H)as ht;rewrite <-hz in ht;exact(P.not_mem_empty M H _ ht).
  - intro hp;apply member in hp as[he|[n[hn he]]].
    + exact(P.pt_ne_empty M H he).
    + exact(successor_nonpoint n(eq_sym he)).
Qed.
Theorem maps:forall w,w<>0->forall S,P.mem C S(Families.strictU C M w)->P.mem C(fibre S)(Families.strictU C M w).
Proof.
  intros w hw S hs;apply(Families.mem_strictU_pos C M H w _ hw)in hs as[hs strictS].
  apply(Families.mem_strictU_pos C M H w _ hw);split;[|apply strict].
  pose proof(@P.tg_positive V C M H w hw)as hu;unfold fibre.
  apply(P.tg_union_mem M H);[exact hu|apply(P.tg_pair_mem M H);[exact hu| |]].
  - apply(P.tg_sing_mem M H);[exact hu|apply(Families.empty_mem_tg C M H)].
  - apply(P.tg_image_mem M H);[exact hu|exact hs|].
    intros n hn;pose proof(proj1 hu S n hs hn)as hnU;unfold Ordinals.vsucc.
    apply(P.tg_union_mem M H);[exact hu|apply(P.tg_pair_mem M H);[exact hu|exact hnU|]].
    apply(P.tg_sing_mem M H);assumption.
Qed.
Theorem omega_closed:Families.Subset C(fibre(Ordinals.omega C M))(Ordinals.omega C M).
Proof.
  intros x hx;apply member in hx as[->|[n[hn ->]]];[exact(Ordinals.empty_mem_omega M H)|exact(Ordinals.vsucc_mem_omega M H n hn)].
Qed.
Theorem least:forall S,Families.Subset C(fibre S)S->Families.Subset C(Ordinals.omega C M)S.
Proof.
  intros S closed x hx;apply(proj1(Ordinals.mem_omega M H x)hx S);split.
  - apply closed;apply zero.
  - intros n hn;apply closed;apply member;right;exists n;auto.
Qed.
End Fibre.
End StoredNatFibre.
Print Assumptions StoredNatFibre.maps.
Print Assumptions StoredNatFibre.least.
