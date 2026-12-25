(** Old arity alone imposes no upper bound on peeled singleton cost,
    even at two publicly admitted declarations. Hide every body of
    a valid numerical call graph with one metadata tag. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ComposeTable AtomCost.
From Joint Require SeedInstall SpineInfer BottomCost BottomCheck BottomCompare
  BottomInfer BottomEntry HorizonAdmit AfterRun GateAdmit ComposeCert ComposeAdmit
  ComposeInfer.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Double CostTable.
From Peel Require Strip Lookup Path.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition tagged a w :=
  ELam NameAnon BDefault (paint a) (EMData (calls w (EBVar 0))).
Definition item a j w := entry exposed (index j) [] (paint (D a)) (tagged a w).
Definition ask a j w := submit exposed (index j) [] (paint (D a)) (tagged a w).
Fixpoint rows a (gs:graph) :=
  match gs with []=>[] | w::xs=>item a (length xs) w::rows a xs end.
Fixpoint inputs a (gs:graph) :=
  match gs with []=>[] | w::xs=>inputs a xs++[ask a (length xs) w] end.

Lemma recover a gs : Strip.erase (rows a gs)=table a gs.
Proof.
  unfold Strip.erase. induction gs as [|w gs ih];[reflexivity|].
  cbn [rows table map]. rewrite ih. now destruct w.
Qed.

Lemma hidden a gs : Double.arity (rows a gs) 0.
Proof.
  induction gs as [|w gs ih];intros n u hit;[discriminate|].
  unfold read in hit. cbn [rows find_decl] in hit.
  destruct (name_eqb _ _) eqn:eq;[discriminate|]. exact (ih n u hit).
Qed.

Lemma size a gs : length (rows a gs)=length gs.
Proof. induction gs;[reflexivity|cbn [rows length];congruence]. Qed.

Lemma fresh a gs : find_decl (index (length gs)) (rows a gs)=None.
Proof.
  pose proof (@ComposeTable.fresh a gs _ (Nat.le_refl _)) as fresh.
  rewrite <-recover,Lookup.lookup in fresh. now destruct (find_decl _ _).
Qed.

Lemma found a gs w : below (length gs) w ->
  Forall (SpineInfer.found (rows a gs)) (edges a w).
Proof.
  unfold edges. induction 1 as [|j u lt _ ih];constructor;[|exact ih].
  clear ih. induction gs as [|v gs smaller];[inversion lt|].
  cbn [length] in lt. change (SpineInfer.found
     (item a (length gs) v::rows a gs) (edge a j)).
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - exists exposed,(tagged a v). cbn [SpineInfer.key edge find_decl].
    change (decl_name (item a (length gs) v)) with (index (length gs)).
    now rewrite name_eqb_refl.
  - destruct (smaller ltac:(lia)) as (s & val & get).
    exists s,val. cbn [SpineInfer.key edge find_decl].
    change (decl_name (item a (length gs) v)) with (index (length gs)).
    now rewrite SeedInstall.distinct by lia.
Qed.

Lemma inner a gs w n : below (length gs) w ->
  BottomInfer.step (rows a gs) (S n) (ctx [a]) (EMData (calls w (EBVar 0)))=
    BottomCost.answer (S n) (ComposeInfer.sample_of a gs w).
Proof.
  intro ok. unfold ComposeInfer.sample_of. rewrite (proj2 (ComposeInfer.inside _ _) ok).
  change (BottomInfer.step (rows a gs) (S n) (ctx [a]) (calls w (body (var 0)))=
    BottomCost.answer (S n) (ComposeInfer.level a w,returns a)).
  rewrite (spine a),(@SpineInfer.step _ _ [a] (var 0) (S n) (@found a gs w ok)),
    ComposeInfer.cost. reflexivity.
Qed.

Lemma inference a gs w n : below (length gs) w ->
  infer (S (S n)) (rows a gs) [] empty_context (tagged a w)=
  infer (S (S n)) (table a gs) [] empty_context (value a w).
Proof.
  intro ok. pose proof (@BottomInfer.binding (rows a gs) (S n) empty_context a _
    (ComposeInfer.sample_of a gs w) (@inner a gs w n ok)) as lhs.
  pose proof (@BottomInfer.binding (table a gs) (S n) empty_context a _
    (ComposeInfer.sample_of a gs w) (@ComposeInfer.inner a gs w n)) as rhs.
  exact (eq_trans lhs (eq_sym rhs)).
Qed.

Lemma checking a gs w n : below (length gs) w ->
  check (S (S n)) (rows a gs) [] empty_context (tagged a w) (paint (D a))=
  check (S (S n)) (table a gs) [] empty_context (value a w) (paint (D a)).
Proof.
  intro ok. unfold check. rewrite !BottomCheck.sort.
  cbn [Syntax.bind Nat.leb].
  rewrite (@inference a gs w n ok),ComposeAdmit.inference.
  destruct (ComposeAdmit.test _ _);[|cbn [Syntax.bind];reflexivity].
  destruct (_<=?_);[|cbn [Syntax.bind];reflexivity]. cbn [Syntax.bind]. now rewrite !BottomCheck.conversion.
Qed.

Lemma insert a gs w f : below (length gs) w -> ComposeAdmit.price a w<=f ->
  admit f (rows a gs) (ask a (length gs) w)=Accept (rows a (w::gs)).
Proof.
  intros ok free. unfold ask,exposed,submit,admit.
  rewrite BottomEntry.head,fresh,HorizonAdmit.ordinary by reflexivity.
  assert (enough:2<=f) by exact (Nat.le_trans _ _ _ (ComposeAdmit.two a w) free).
  rewrite (proj2 (Nat.leb_le _ _) enough). cbn [Syntax.bind].
  assert (scope:Syntax.scoped 0 (tagged a w)=true)
    by exact (GateAdmit.scope_of_read (ComposeCert.read_value a w)).
  destruct f as [|[|n]];[lia|lia|].
  rewrite scope,(@checking a gs w n ok),ComposeAdmit.checking.
  unfold ComposeAdmit.test. rewrite (proj2 (Nat.leb_le _ _) enough),
    (proj2 (ComposeInfer.inside _ _) ok),(proj2 (Nat.leb_le _ _) free). reflexivity.
Qed.

Theorem public a gs f : valid gs -> ComposeAdmit.limit a gs<=f ->
  check_declarations f [] (inputs a gs)=Accept (rows a gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [valid ComposeAdmit.limit inputs]. intros [ok prior] room.
  apply AfterRun.snoc. exists (rows a gs). split;[apply ih|apply insert];auto;lia.
Qed.

Definition cost env w :=
  let '(d,_,_,_,_):=Path.plan (Path.table env) w in d.

Theorem ladder k n :
  let gs:=Double.ladder k (S n) in
  let env:=rows Double.base gs in
  check_declarations 3 [] (inputs Double.base gs)=Accept env /\
  length env=S n /\ Double.arity env 0 /\ Double.arity (Strip.erase env) k /\
  cost env [index n]=Double.peak k (S n) /\
  exists ds,decide (Strip.erase env) [index n]=Some (ds,[]) /\
            N.of_nat (length ds)=Double.peak k (S n).
Proof.
  intros gs env. assert (ok:check_declarations 3 [] (inputs Double.base gs)=Accept env)
    by (apply public;[apply Double.well_formed|apply Double.price]).
  assert (same:Strip.erase env=Double.graph k (S n)) by apply recover.
  split;[assumption|]. split;[unfold env;rewrite size;apply Double.count|].
  split;[apply hidden|]. split;[rewrite same;apply Double.width|].
  pose proof (@Lookup.admitted _ _ _ ok) as ord.
  destruct (@Path.realize env [index n] ord) as (ds & r & hit & report).
  pose proof (@CostTable.exact _ _ _ _ ord hit) as price.
  rewrite same in price. cbn [CostTable.plan] in price.
  rewrite Double.maximum,N.add_0_r in price. injection price as eq <-.
  unfold cost. rewrite report. split;[symmetry;assumption|].
  exists ds. split;[assumption|symmetry;assumption].
Qed.

Corollary binary n :
  let env:=rows Double.base (Double.ladder 2 (S n)) in
  (cost env [index n]+1=2^N.of_nat (S n))%N.
Proof.
  destruct (ladder 2 n) as (_ & _ & _ & _ & eq & _).
  intro env. unfold env. rewrite eq. apply Double.two.
Qed.

Theorem unbounded k :
  exists batch env x, check_declarations 3 [] batch=Accept env /\
    length env=2 /\ Double.arity env 0 /\
    cost env [x]=N.succ (N.of_nat k).
Proof.
  destruct (ladder k 1) as (ok & size & old & _ & eq & _).
  exists (inputs Double.base (Double.ladder k 2)),(rows Double.base (Double.ladder k 2)),(index 1).
  split;[exact ok|]. split;[exact size|]. split;[exact old|].
  rewrite eq. cbn [Double.peak]. now rewrite N.mul_0_r,N.mul_1_r.
Qed.

Print Assumptions recover.
Print Assumptions hidden.
Print Assumptions size.
Print Assumptions fresh.
Print Assumptions found.
Print Assumptions inner.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions insert.
Print Assumptions public.
Print Assumptions ladder.
Print Assumptions binary.
Print Assumptions unbounded.
