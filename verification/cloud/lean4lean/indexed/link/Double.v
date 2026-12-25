(** The exact maximum pre-continuation expansion count. The only
    size restriction on a selected body is its number of calls.
    Arbitrary outside declarations count as rows but end expansion. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import CostTable.
From Bridge Require Chronology RankPaths.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition arity env k := forall n u,read env n=Some (Forward u) -> length u<=k.

Fixpoint peak (k n:nat) : N :=
  match n with
  | 0=>0%N
  | S j=>N.succ (N.of_nat k * peak k j)
  end.

Lemma zero n : peak 0 (S n)=1%N.
Proof. reflexivity. Qed.
Lemma unary n : peak 1 n=N.of_nat n.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [peak].
  rewrite ih,(Nat2N.inj_succ n). change (N.succ (1*N.of_nat n)=N.succ (N.of_nat n)). now rewrite N.mul_1_l.
Qed.
Lemma series k n :
  (N.of_nat k * peak k n + 1 = (N.of_nat k)^(N.of_nat n) + peak k n)%N.
Proof.
  induction n as [|n ih].
  - cbn [peak]. rewrite N.pow_0_r. lia.
  - cbn [peak]. rewrite Nat2N.inj_succ,N.pow_succ_r'. nia.
Qed.
Theorem formula k n : 2<=k ->
  (((N.of_nat k-1)*peak k n)+1=(N.of_nat k)^(N.of_nat n))%N.
Proof. intro le. pose proof (series k n). nia. Qed.
Lemma two n : (peak 2 n+1=2^(N.of_nat n))%N.
Proof.
  pose proof (@formula 2 n ltac:(lia)) as h.
  change ((1*peak 2 n)+1=2^(N.of_nat n))%N in h. now rewrite N.mul_1_l in h.
Qed.

Lemma word ds w k n :
  (forall x,In x w -> (fst (lookup ds x)<=peak k n)%N) ->
  (fst (plan ds w)<=N.of_nat (length w)*peak k n)%N.
Proof.
  induction w as [|x t ih];intro bound;[apply N.le_refl|].
  specialize (ih (fun y m=>bound y (or_intror m))).
  specialize (bound x (or_introl eq_refl)). cbn [plan length].
  rewrite Nat2N.inj_succ,N.mul_succ_l. destruct (lookup ds x) as [p [|i r]];
    destruct (plan ds t);cbn [fst] in *;lia.
Qed.

Lemma limit env k : RankPaths.decreases env (Chronology.stamp env) -> arity env k ->
  forall n x,Chronology.stamp env x<=n -> (fst (lookup (table env) x)<=peak k n)%N.
Proof.
  intros dec width n. induction n as [|n ih];intros x small;rewrite (first env x (dec x)).
  - assert (abs:find_decl x env=None).
    { destruct (find_decl x env) eqn:e;[|reflexivity].
      pose proof (proj2 (Chronology.positive env x) ltac:(unfold Chronology.present;congruence)).
      lia. }
    unfold read. rewrite abs. apply N.le_refl.
  - destruct (read env x) as [[| |u]|] eqn:get;try apply N.le_0_l.
    cbn [charge bump fst peak]. apply (proj1 (N.succ_le_mono _ _)).
    eapply N.le_trans.
    + apply (@word _ u k n). intros y m. apply ih. specialize (dec x u get y m). lia.
    + apply N.mul_le_mono_r. specialize (width x u get). lia.
Qed.

Theorem upper env k w : Chronology.ordered env -> arity env k ->
  (fst (plan (table env) w)<=N.of_nat (length w)*peak k (length env))%N.
Proof.
  intros ord width. apply word. intros x _.
  exact (@limit env k (decreases ord) width _ x (Chronology.range env x)).
Qed.
Theorem binary env x ds r :
  Chronology.ordered env -> arity env 2 -> decide env [x]=Some (ds,r) ->
  (N.of_nat (length ds)+1<=2^(N.of_nat (length env)))%N.
Proof.
  intros ord width hit. pose proof (@upper env 2 [x] ord width) as bound.
  rewrite (@exact env [x] ds r ord hit) in bound.
  change (N.of_nat (length ds)<=1*peak 2 (length env))%N in bound.
  rewrite N.mul_1_l in bound. rewrite <-two. lia.
Qed.

(** The oldest body is the identity. Each following one calls the
    immediately preceding declaration k times. The common domain
    is the bottom leaf. *)
From Joint Require Arrows SeedTower ComposeData ComposeTable ComposeAdmit.

Definition links (k j:nat) := match j with 0=>[] | S t=>repeat t k end.
Fixpoint ladder k n : ComposeData.graph :=
  match n with 0=>[] | S j=>links k j::ladder k j end.
Definition base := Arrows.leaf 0.
Definition graph k n := ComposeTable.table base (ladder k n).
Definition batch k n := ComposeTable.inputs base (ladder k n).

Lemma count k n : length (ladder k n)=n.
Proof. induction n;cbn [ladder length];congruence. Qed.
Lemma size k n : length (graph k n)=n.
Proof. unfold graph. rewrite ComposeTable.length_table. apply count. Qed.
Lemma well_formed k n : ComposeData.valid (ladder k n).
Proof.
  induction n as [|n ih];[exact I|].
  cbn [ladder ComposeData.valid]. split;[|exact ih]. rewrite count.
  destruct n as [|m];[constructor|]. unfold links. apply Forall_forall.
  intros x mem. apply repeat_spec in mem. lia.
Qed.
Lemma price k n : ComposeAdmit.limit base (ladder k n)<=3.
Proof.
  induction n as [|n ih];[apply Nat.le_0_l|].
  cbn [ladder ComposeAdmit.limit]. apply Nat.max_lub;[|assumption].
  destruct (links k n);vm_compute;lia.
Qed.
Theorem public k n : check_declarations 3 [] (batch k n)=Accept (graph k n).
Proof.
  unfold batch,graph. apply ComposeAdmit.public.
  split;[apply well_formed|split;[apply price|reflexivity]].
Qed.

Lemma spell u x : ComposeTable.calls u x=wrap (map SeedTower.index u) x.
Proof. induction u;[reflexivity|]. cbn [ComposeTable.calls map wrap]. now rewrite IHu. Qed.

Lemma front n j u : name_eqb n (SeedTower.index j)=true ->
  read [ComposeTable.node base j u] n=Some (Forward (map SeedTower.index u)).
Proof.
  intro eq. unfold read. cbn [find_decl].
  change (name_eqb n (decl_name (ComposeTable.node base j u))) with
    (name_eqb n (SeedTower.index j)).
  rewrite eq.
  change (option_map Forward (parse (ComposeTable.calls u (EBVar 0))) = Some (Forward (map SeedTower.index u))).
  now rewrite spell,encode.
Qed.

Lemma top k n : graph k (S n)=ComposeTable.node base n (links k n)::graph k n.
Proof. unfold graph. cbn [ladder ComposeTable.table]. now rewrite count. Qed.
Lemma width k n : arity (graph k n) k.
Proof.
  induction n as [|n ih];intros x u hit;[discriminate|]. rewrite top in hit.
  destruct (name_eqb x (SeedTower.index n)) eqn:e.
  - assert (same:read (ComposeTable.node base n (links k n)::graph k n) x=
      read [ComposeTable.node base n (links k n)] x).
    { unfold read. cbn [find_decl].
      change (name_eqb x (decl_name (ComposeTable.node base n (links k n)))) with
        (name_eqb x (SeedTower.index n)). now rewrite e. }
    rewrite same,(@front _ _ _ e) in hit. injection hit as <-.
    rewrite length_map. destruct n as [|m];[apply Nat.le_0_l|now cbn [links];rewrite repeat_length].
  - apply (ih x). unfold read in hit. cbn [find_decl] in hit.
    change (name_eqb x (decl_name (ComposeTable.node base n (links k n)))) with
      (name_eqb x (SeedTower.index n)) in hit. now rewrite e in hit.
Qed.

Lemma copies ds x h : lookup ds x=(h,[]) ->
  forall k,plan ds (repeat x k)=((N.of_nat k*h)%N,[]).
Proof.
  intros get k. induction k as [|k ih];[reflexivity|].
  cbn [repeat plan]. rewrite get,ih,Nat2N.inj_succ,N.mul_succ_l,N.add_comm. reflexivity.
Qed.

Lemma maximum k n :
  lookup (table (graph k (S n))) (SeedTower.index n)=(peak k (S n),[]).
Proof.
  induction n as [|n ih];rewrite top;cbn [table lookup].
  - change (decl_name (ComposeTable.node base 0 (links k 0))) with (SeedTower.index 0).
    rewrite name_eqb_refl,(@front _ _ _ (name_eqb_refl _)).
    cbn [charge links map plan bump fst snd peak]. now rewrite N.mul_0_r.
  - change (decl_name (ComposeTable.node base (S n) (links k (S n)))) with (SeedTower.index (S n)).
    rewrite name_eqb_refl,(@front _ _ _ (name_eqb_refl _)).
    unfold charge,links. rewrite map_repeat,(@copies _ _ _ ih k). reflexivity.
Qed.

Definition query n m := repeat (SeedTower.index (Nat.pred n)) m.

Lemma cost k n m : fst (plan (table (graph k n)) (query n m))=
  (N.of_nat m * peak k n)%N.
Proof.
  destruct n as [|n].
  - cbn [peak]. rewrite N.mul_0_r. destruct m;reflexivity.
  - unfold query. cbn [Nat.pred]. now rewrite (@copies _ _ _ (maximum k n) m).
Qed.

Theorem sharp k n m :
  exists ds r,decide (graph k n) (query n m)=Some (ds,r) /\
     N.of_nat (length ds)=(N.of_nat m * peak k n)%N.
Proof.
  destruct (@CostTable.public 3 _ _ (query n m) (public k n)) as (ds & r & hit & priced).
  exists ds,r. split;[exact hit|].
  pose proof (cost k n m) as eq. rewrite priced in eq. exact eq.
Qed.

(** Exact universal bound, ranging over all successful public batches
    with exactly n rows and all queries of length m. When n=0 the
    query may contain missing names, and its expansion cost is zero. *)
Theorem spectrum k n m bound :
  (forall f rs env w ds r,check_declarations f [] rs=Accept env ->
    length env=n -> arity env k -> length w=m -> decide env w=Some (ds,r) ->
    (N.of_nat (length ds)<=bound)%N) <->
  (N.of_nat m * peak k n <= bound)%N.
Proof.
  split.
  - intro all. destruct (sharp k n m) as (ds & r & hit & price).
    rewrite <-price. eapply all;[apply public|apply size|apply width|apply repeat_length|exact hit].
  - intros cap f rs env w ds r ok len fan number hit.
    pose proof (@Chronology.chronological f rs env ok) as ord.
    pose proof (@upper env _ w ord fan) as price.
    rewrite (@CostTable.exact env w ds r ord hit),len,number in price.
    exact (N.le_trans _ _ _ price cap).
Qed.

Theorem binary_witness n :
  exists rs env x ds r,check_declarations 3 [] rs=Accept env /\
    length env=n /\ arity env 2 /\ decide env [x]=Some (ds,r) /\
    (N.of_nat (length ds)+1=2^(N.of_nat n))%N.
Proof.
  destruct (sharp 2 n 1) as (ds & r & hit & eq).
  exists (batch 2 n),(graph 2 n),(SeedTower.index (Nat.pred n)),ds,r.
  split;[apply public|]. split;[apply size|]. split;[apply width|].
  split;[exact hit|]. rewrite eq.
  change (1*peak 2 n+1=2^N.of_nat n)%N. rewrite N.mul_1_l. apply two.
Qed.

Print Assumptions zero.
Print Assumptions unary.
Print Assumptions series.
Print Assumptions formula.
Print Assumptions two.
Print Assumptions word.
Print Assumptions limit.
Print Assumptions upper.
Print Assumptions binary.
Print Assumptions count.
Print Assumptions size.
Print Assumptions well_formed.
Print Assumptions price.
Print Assumptions public.
Print Assumptions spell.
Print Assumptions front.
Print Assumptions top.
Print Assumptions width.
Print Assumptions copies.
Print Assumptions maximum.
Print Assumptions cost.
Print Assumptions sharp.
Print Assumptions spectrum.
Print Assumptions binary_witness.
