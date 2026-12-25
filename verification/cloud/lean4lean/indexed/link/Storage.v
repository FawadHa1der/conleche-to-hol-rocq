(** Count the significant bits of the binary cost and one slot per
    name in the residual. The bound applies to the actual summaries
    even on malformed or cyclic tables. It does not assert that a
    malformed table has the intended chronological semantics. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan.
From Bridge Require Import CostTable.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition arity d :=
  match read [d] (decl_name d) with Some (Forward u)=>length u | _=>0 end.
Fixpoint occurrences env :=
  match env with []=>0 | d::e=>arity d+occurrences e end.
Definition slots (q:cost) := N.to_nat (N.size (fst q))+length (snd q).

Lemma bits d k : N.to_nat d<2^k -> N.to_nat (N.size d)<=k.
Proof.
  intro small. destruct (N.eq_dec d 0%N) as [->|nonzero];[cbn;lia|].
  assert (bound:N.to_nat d < N.to_nat (2^N.of_nat k)).
  { rewrite N2Nat.inj_pow,Nat2N.id. exact small. }
  assert (log:(N.log2 d<N.of_nat k)%N).
  { apply N.log2_lt_pow2;lia. }
  rewrite N.size_log2 by assumption. lia.
Qed.

Lemma power k : S k<=2^k.
Proof. induction k;[constructor|]. rewrite Nat.pow_succ_r by lia. lia. Qed.

(** Split the body occurrences between a work budget a and a
    residual budget b shared by all rows. A stopped row contributes
    at most b extra names beyond the blocking head. *)
Definition fits a b (q:cost) :=
  let '(d,r):=q in
  match r with
  | []=>N.to_nat d<=2^a
  | _::t=>N.to_nat d<2^a /\ length t<=b
  end.

Lemma weaken a b p q z : a<=p -> b<=q -> fits a b z -> fits p q z.
Proof.
  intros le more. pose proof (Nat.pow_le_mono_r 2 a p ltac:(lia) le).
  destruct z as [d [|x t]];cbn [fits];lia.
Qed.

Lemma free a b n : fits a b (block n).
Proof. pose proof (power a). change (0 < 2^a /\ 0 <= b). lia. Qed.

Lemma fetch a b ds : Forall (fun pair=>fits a b (snd pair)) ds ->
  forall n,fits a b (lookup ds n).
Proof.
  induction ds as [|[x q] ds ih];intros ok n;[apply free|].
  inversion ok;subst. cbn [lookup]. destruct (name_eqb _ _);[assumption|now apply ih].
Qed.

(** A stopped word pays for i completed calls and a partial one.
    The remainder of the word survives verbatim. *)
Definition bill a b m (q:cost) :=
  let '(d,r):=q in
  match r with
  | []=>N.to_nat d<=m*2^a
  | _::_=>exists i,i<m /\ N.to_nat d<S i*2^a /\ length r+i<=b+m
  end.

Lemma word a b ds : Forall (fun pair=>fits a b (snd pair)) ds ->
  forall w,bill a b (length w) (plan ds w).
Proof.
  intro ok. induction w as [|n t ih];[cbn;lia|].
  pose proof (@fetch a b ds ok n) as row.
  cbn [length plan]. destruct (lookup ds n) as [d [|x r]].
  - cbn [fits] in row. destruct (plan ds t) as [e [|y s]];cbn [bill] in *.
    + rewrite N2Nat.inj_add,Nat.mul_succ_l. lia.
    + destruct ih as (i & lt & small & keep). exists (S i).
      rewrite N2Nat.inj_add. rewrite (Nat.mul_succ_l (S i)). lia.
  - cbn [fits] in row. cbn [List.app bill]. exists 0.
    rewrite Nat.mul_1_l. cbn [length]. rewrite length_app. lia.
Qed.

Lemma allocate a b ds n cmd : Forall (fun pair=>fits a b (snd pair)) ds ->
  exists p q,a<=p /\ b<=q /\
    p+q=(match cmd with Some (Forward u)=>length u | _=>0 end)+a+b /\
    fits p q (charge ds n cmd).
Proof.
  intro ok. destruct cmd as [[| |u]|].
  1,2,4: exists a,b;split;[lia|];split;[lia|];split;[lia|apply free].
  pose proof (@word a b ds ok u) as amount.
  cbn [charge]. unfold bump. destruct (plan ds u) as [d [|x t]].
  - exists (a+length u),b. split;[lia|]. split;[lia|]. split;[lia|].
    cbn [fits fst snd bill] in *. rewrite N2Nat.inj_succ,Nat.pow_add_r.
    pose proof (power a). pose proof (power (length u)). nia.
  - cbn [bill] in amount. destruct amount as (i & lt & paid & kept).
    exists (a+S i),(b+(length u-S i)). split;[lia|]. split;[lia|]. split;[lia|].
    cbn [fits fst snd]. rewrite N2Nat.inj_succ,Nat.pow_add_r.
    cbn [length] in kept. pose proof (power a). pose proof (power (S i)). nia.
Qed.

Theorem split_budget env :
  exists a b,a+b=occurrences env /\ Forall (fun pair=>fits a b (snd pair)) (table env).
Proof.
  induction env as [|d e (a & b & sum & ok)].
  - exists 0,0. split;constructor.
  - destruct (@allocate a b _ (decl_name d) (read [d] (decl_name d)) ok)
      as (p & q & le & more & count & row).
    exists p,q. split.
    + cbn [occurrences]. unfold arity. rewrite count,<-sum. lia.
    + cbn [table]. constructor;[exact row|].
      eapply Forall_impl;[|exact ok]. intros x prior. exact (@weaken a b p q _ le more prior).
Qed.

Theorem compact env w :
  slots (plan (table env) w)<=occurrences env+length w.
Proof.
  destruct (split_budget env) as (a & b & sum & ok).
  pose proof (@word a b _ ok w) as amount.
  destruct (plan _ _) as [d [|x t]];unfold slots;cbn [snd fst length bill] in *.
  - assert (lt:N.to_nat d < 2^(a+length w)).
    { rewrite Nat.pow_add_r. pose proof (power a). pose proof (power (length w)). nia. }
    pose proof (@bits d _ lt). lia.
  - destruct amount as (i & lt & paid & kept).
    assert (small:N.to_nat d < 2^(a+i)).
    { rewrite Nat.pow_add_r. pose proof (power i). nia. }
    pose proof (@bits d _ small). cbn [length] in kept. lia.
Qed.

Print Assumptions bits.
Print Assumptions power.
Print Assumptions weaken.
Print Assumptions free.
Print Assumptions fetch.
Print Assumptions word.
Print Assumptions allocate.
Print Assumptions split_budget.
Print Assumptions compact.

Lemma entry_bound a b q : fits a b q -> slots q<=a+b+1.
Proof.
  destruct q as [d [|x t]];unfold slots;cbn [fits fst snd length].
  - intro small. assert (lt:N.to_nat d < 2^(S a)).
    { rewrite Nat.pow_succ_r by lia. pose proof (power a). lia. }
    pose proof (@bits d _ lt). lia.
  - intros [lt tail]. pose proof (@bits d _ lt). lia.
Qed.

Theorem lookup_bound env n :
  slots (lookup (table env) n)<=occurrences env+1.
Proof.
  destruct (split_budget env) as (a & b & sum & ok).
  rewrite <-sum. exact (@entry_bound a b _ (@fetch a b _ ok n)).
Qed.

Fixpoint stored (ds:rows) :=
  match ds with []=>0 | (_,q)::ds=>slots q+stored ds end.

Lemma entries ds a b : Forall (fun pair=>fits a b (snd pair)) ds ->
  stored ds<=length ds*(a+b+1).
Proof.
  induction ds as [|[n q] ds ih];intro ok;[reflexivity|].
  inversion ok as [|? ? row tail];subst. cbn [stored length].
  pose proof (@entry_bound a b q row). specialize (ih tail).
  rewrite Nat.mul_succ_l. lia.
Qed.

Theorem aggregate env :
  stored (table env)<=length env*(occurrences env+1).
Proof.
  destruct (split_budget env) as (a & b & sum & ok).
  rewrite <-sum,<-CostTable.size. now apply entries.
Qed.

(** A single identity followed by an unknown head and any remaining
    word attains the query bound. *)
Theorem tight tail :
  let env:=[Test.row 0 []] in let w:=Test.key 0::Test.key 1::tail in
  slots (plan (table env) w)=occurrences env+length w.
Proof. cbn zeta. change (1+length (Test.key 1::tail)=0+length (Test.key 0::Test.key 1::tail)).
  reflexivity.
Qed.

(** Linear input size can still give quadratic total residual lengths,
    counting each stored row separately. This counts logical entries,
    not machine bytes or distinct physical allocations. *)
Definition seed :=
  Build_declaration (Test.key 0) [] Test.T None DAssumption HintOpaque.
Fixpoint staircase k :=
  match k with
  | 0=>[seed]
  | S n=>Test.row (S n) [Test.key n;Test.key 0]::staircase n
  end.

Lemma next k :
  table (staircase (S k))=
   (Test.key (S k),bump (plan (table (staircase k)) [Test.key k;Test.key 0]))::
   table (staircase k).
Proof.
  cbn [staircase table charge]. unfold read. cbn [find_decl].
  now rewrite name_eqb_refl.
Qed.

Lemma trail k :
  length (snd (lookup (table (staircase k)) (Test.key k)))=S k.
Proof.
  induction k as [|k ih];[reflexivity|].
  rewrite next. cbn [lookup]. rewrite name_eqb_refl.
  cbn [bump snd plan].
  destruct (lookup (table (staircase k)) (Test.key k)) as [d [|x t]];[discriminate|].
  change (length ((x::t)++[Test.key 0])=S (S k)).
  rewrite length_app. cbn [snd length] in *. lia.
Qed.

Theorem quadratic k :
  length (staircase k)=S k /\ occurrences (staircase k)=2*k /\
    S k*(k+2)<=2*stored (table (staircase k)).
Proof.
  induction k as [|k (rows & occ & lower)];[repeat split;constructor|].
  split;[cbn [staircase length];congruence|]. split.
  - cbn [staircase occurrences]. unfold arity,read. cbn [find_decl]. rewrite name_eqb_refl.
    change (2+occurrences (staircase k)=2*S k). lia.
  - pose proof (trail (S k)) as long.
    rewrite next in long |- *. cbn [lookup] in long. rewrite name_eqb_refl in long.
    cbn [stored]. unfold slots. nia.
Qed.

Print Assumptions entry_bound.
Print Assumptions lookup_bound.
Print Assumptions entries.
Print Assumptions aggregate.
Print Assumptions tight.
Print Assumptions next.
Print Assumptions trail.
Print Assumptions quadratic.
