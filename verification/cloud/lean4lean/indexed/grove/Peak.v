(** The exact spectrum of public checking thresholds at a fixed
    number of syntax nodes. Type annotations are excluded, following
    DoubleRun.size. The minimum numeral is an arbitrary parameter. *)
From Stdlib Require Import List Arith Bool Lia.
From Weave Require Pair Iter.
From Weave Require Import Witness.
From Grove Require Import Forest Admit.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition runs x:=Pair.executes b op b Iter.pass (top x) [] id.
Definition attainable r s e:=exists x,valid r x /\ size x=s /\
  forall f,runs x f <-> 2+e<=f.

Lemma shape r s e :
  attainable r s e <-> exists x,valid r x /\ size x=s /\ peak x-5=e.
Proof.
  split.
  - intros (x&v&sz&curve). exists x. split;[assumption|]. split;[assumption|].
    specialize (curve (2+e)) as lo. specialize (curve (2+(peak x-5))) as hi.
    unfold runs in lo,hi. rewrite Admit.exact in lo,hi. lia.
  - intros (x&v&sz&eq). exists x. split;[assumption|]. split;[assumption|].
    intro f. unfold runs. now rewrite Admit.exact,eq.
Qed.

Lemma even x : exists k,size x=2*k.
Proof.
  assert (even:forall q,exists k,cost q=2*k).
  { induction q as [j|l [m L] u [n R]].
    - exists (j+2). cbn [cost]. lia.
    - exists (m+n). cbn [cost]. lia. }
  induction x as [|q x [n sz]];[now exists 2|].
  destruct (even q) as [m e]. exists (m+n). cbn [size]. lia.
Qed.

Lemma floor r x : valid r x -> 4<=size x /\ (size x=4 \/ 2*r+8<=size x).
Proof.
  induction x as [|q x ih];[cbn;lia|].
  intros [ok good]. pose proof (@height_bound 0 q r ok).
  specialize (ih good). cbn [size]. lia.
Qed.

(** Repeated left applications force comparisons deeper into
    the binary tower. Padding one numeral adjusts size independently. *)
Fixpoint comb r d n:=match n with
  | 0=>join (num r) (num (r+d))
  | S k=>join (comb r d k) (num r)
  end.

Lemma valid_comb r d n : good r (comb r d n).
Proof. induction n;cbn [good comb];intuition lia. Qed.

Lemma price_comb r d n : cost (comb r d n)=(2*r+4)*(n+2)+2*d.
Proof. induction n;cbn [comb cost];nia. Qed.

Lemma depth_comb r d n h : height h (comb r d n)=h+(n+2).
Proof.
  induction n as [|n ih] in h|-*;cbn [comb height].
  - destruct (r+d),r;lia.
  - rewrite ih. destruct r;lia.
Qed.

Theorem base_case r s : attainable r s 0 <->
  (exists k,s=2*k) /\ (s=4 \/ 2*r+8<=s).
Proof.
  rewrite shape. split.
  - intros (x&ok&<-&_). exact (conj (even x) (proj2 (@floor r x ok))).
  - intros [[m sz] [eq|ge]].
    + exists base. cbn. auto.
    + exists (push (num (m-4)) base). cbn [valid good size cost peak height].
      destruct (m-4) eqn:a;cbn;intuition lia.
Qed.

Theorem excess r s e : 0<e ->
  (attainable r s e <-> (exists k,s=2*k) /\ (2*r+4)*(e+5)+4<=s).
Proof.
  intro positive. rewrite shape. split.
  - intros (x&ok&<-&eq). split;[apply even|].
    replace (e+5) with (peak x) by lia. exact (@capacity x r ok).
  - intros [[m sz] room]. set (d:=m-((r+2)*(e+5)+2)).
    exists (push (comb r d (e+3)) base). split;[exact (conj (valid_comb r d _) I)|].
    cbn [size peak]. rewrite price_comb,depth_comb. split;[unfold d;nia|lia].
Qed.

Theorem spectrum r s e : attainable r s e <->
  (exists k,s=2*k) /\ (s=4 \/ 2*r+8<=s) /\ (e=0 \/ (2*r+4)*(e+5)+4<=s).
Proof.
  destruct e as [|e];[rewrite base_case;tauto|].
  rewrite excess by lia. split.
  - intros [even room]. split;[assumption|]. nia.
  - intros [even [_ [bad|room]]];[discriminate|auto].
Qed.

Theorem first_failure s :
  (exists x,valid 2 x /\ size x=s /\ ~runs x 2) <->
  (exists k,s=2*k) /\ 52<=s.
Proof.
  split.
  - intros (x&ok&<-&fail). split;[apply even|].
    unfold runs in fail. rewrite Admit.exact in fail. pose proof (@capacity x 2 ok). lia.
  - intros [even room]. destruct (proj2 (@excess 2 s 1 (Nat.lt_0_succ _)) (conj even room))
      as (x&ok&sz&curve). exists x. split;[assumption|]. split;[assumption|].
    rewrite curve. lia.
Qed.

Print Assumptions shape.
Print Assumptions even.
Print Assumptions floor.
Print Assumptions valid_comb.
Print Assumptions price_comb.
Print Assumptions depth_comb.
Print Assumptions base_case.
Print Assumptions excess.
Print Assumptions spectrum.
Print Assumptions first_failure.
