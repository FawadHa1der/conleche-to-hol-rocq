(** Readability of a name depends on the scratch flag, both tiers of the
    name counts, and parent links. A change to the string bytes need not
    preserve the denoted name, but cannot make a finite read fail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLProtectedArray AguaLProtectedControlCell
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePhysicalView
  AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLEnvPromoteCv
  AguaLPendingPersistentCode AguaLPendingLqPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLProtectedArray AguaLProtectedControlCell
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePhysicalView
  AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLEnvPromoteCv
  AguaLPendingPersistentCode AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingNameFrame.
Local Notation P := AguaCheckerSourceProgram.

Definition banks := [132%nat;140%nat;133%nat;141%nat;134%nat;142%nat].
Definition arrays := 136%nat :: 35%nat :: 37%nat :: banks.
Definition cells := [W 1;W 34;W 35;W 36;W 37;W 38;W 39].
Definition safe c :=
  forallb (fun n => arraySafeb n active c) arrays &&
  forallb (fun w => controlSafeb w active c) cells.
Definition policy (p:program) :=
  forallb (fun e => negb (active (fst e)) || safe (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall f fd,
  active f = true -> lookup p f = Some fd -> safe (body fd) = true.
Proof.
  induction p as [|[g d] rest IH];intros All f fd Good At;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb f g) eqn:E.
  - apply String.eqb_eq in E. subst g. injection At as Same. subst fd.
    rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good At).
Qed.
Lemma member_counts c d :
  In c [CAnon;CStr;CNum] -> 0 <= d < 2 ->
  In (add (countAddress (constructorSchema c)) (W d)) cells.
Proof.
  intros [<-|[<-|[<-|[]]]] Small;
    assert (d = 0 \/ d = 1) as [ -> | -> ] by lia;
    unfold cells;cbn [In];repeat first [left;reflexivity | right].
Qed.
Local Opaque AguaCheckerSourceProgram W U add run exec invoke.
Lemma array_closed a : In a arrays -> ArrayClosed a active P.
Proof.
  intros Member f fd Good At. pose proof (closed _ checked _ _ Good At) as All.
  unfold safe in All. apply andb_true_iff in All as [A _].
  rewrite forallb_forall in A. exact (A a Member).
Qed.
Lemma cell_closed w : In w cells -> ControlClosed w active P.
Proof.
  intros Member f fd Good At. pose proof (closed _ checked _ _ Good At) as All.
  unfold safe in All. apply andb_true_iff in All as [_ C].
  rewrite forallb_forall in C. exact (C w Member).
Qed.
Definition Frame m t :=
  (forall a, In (arr a) arrays -> words t a = words m a) /\
  (forall w, In w cells -> readWord t (tier0 1) w = readWord m (tier0 1) w).
Lemma call k f args m vs t :
  active f = true -> run P k f args m = Ok (vs,t) -> Frame m t.
Proof.
  intros Good Run. pose proof (from_run _ _ _ _ _ _ Run) as Invoke.
  split.
  - intros a Known. exact (call_array_preserved _ _ _ k _ _ _ _ _
      (array_closed _ Known) Good Invoke a eq_refl).
  - intros w Known. exact (call_control_preserved _ _ _ k _ _ _ _ _
      (cell_closed _ Known) Good Invoke).
Qed.

(** A single induction covers both kinds of observation. *)
Lemma prefix {A:Type} (test:stmt -> bool) (observe:mem -> A)
    (Closed:forall f fd, active f = true -> lookup P f = Some fd -> test (body fd) = true)
    (SeqTest:forall a b, test (Seq a b) = (test a && test b))
    (IfTest:forall cond a b, test (Ite cond a b) = (test a && test b))
    (LoopTest:forall cond a, test (While cond a) = test a)
    (CallTest:forall xs f es, test (Call xs f es) = active f)
    (Keep:forall k c s t, test c = true -> step P (exec P k) c s = Ok (Normal,t) ->
      observe (heap t) = observe (heap s))
    root fuel args m owner n c s :
  active root = true -> Reach root fuel args m owner n c s ->
  test c = true /\ observe (heap s) = observe m.
Proof.
  intros Good Path. induction Path as
    [fd Lookup|owner k u v s Path IH|owner k u v s mid Path IH Run
    |owner k cond u v s b Path IH Guard|owner k cond u s Path IH Guard
    |owner k cond u s mid Path IH Guard Run
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - exact (conj (Closed _ _ Good Lookup) eq_refl).
  - rewrite SeqTest,andb_true_iff in IH. exact (conj (proj1 (proj1 IH)) (proj2 IH)).
  - rewrite SeqTest,andb_true_iff in IH. destruct IH as [[Left Right] Eq].
    exact (conj Right (eq_trans (Keep k u s mid Left Run) Eq)).
  - rewrite IfTest,andb_true_iff in IH. destruct IH as [[Left Right] Eq].
    split; [destruct b;assumption|exact Eq].
  - rewrite LoopTest in IH. exact IH.
  - rewrite LoopTest in IH |- *. destruct IH as [Safe Eq].
    exact (conj Safe (eq_trans (Keep k u s mid Safe Run) Eq)).
  - rewrite CallTest in IH. exact (conj (Closed _ _ (proj1 IH) Lookup) (proj2 IH)).
Qed.
Lemma preserved root fuel args m owner n c s :
  active root = true -> Reach root fuel args m owner n c s -> Frame m (heap s).
Proof.
  intros Good Path. split.
  - intros a Known. pose proof (array_closed _ Known) as Check.
    refine (proj2 (prefix (arraySafeb (arr a) active) (fun t => words t a)
      Check (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) _ _ _ _ _ _ _ _ _ Good Path)).
    intros k u v t Safe Run.
    exact (step_array_preserved _ _ _ _ Check (exec_array_preserved _ _ _ k Check)
      u v Normal t Safe Run a eq_refl).
  - intros w Known. pose proof (cell_closed _ Known) as Check.
    refine (proj2 (prefix (controlSafeb w active) (fun t => readWord t (tier0 1) w)
      Check (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) _ _ _ _ _ _ _ _ _ Good Path)).
    intros k u v t Safe Run.
    exact (step_control_preserved _ _ _ _ Check (exec_control_preserved _ _ _ k Check)
      u v Normal t Safe Run).
Qed.
Lemma load m t a i : Frame m t -> In a arrays ->
  ld64 t (tier0 a) i = ld64 m (tier0 a) i.
Proof. intros [A _] I. unfold ld64. now rewrite (A (tier0 a) I). Qed.

Definition link (n:nameNode) := match n with
  | NodeAnon => None | NodeStr p _ | NodeNum p _ => Some p end.
Lemma count_same m t c d : Frame m t -> In c [CAnon;CStr;CNum] -> 0 <= d < 2 ->
  count (constructorSchema c) t (W d) = count (constructorSchema c) m (W d).
Proof. intros [_ C] Row Small. exact (C _ (member_counts _ _ Row Small)). Qed.
Lemma parent_same m t c d i : Frame m t -> In (recordArray (constructorSchema c)) arrays ->
  field (constructorSchema c) t d i (W 0) = field (constructorSchema c) m d i (W 0).
Proof.
  intros [A _] Row. unfold field,readWord.
  now rewrite (A (tierA (recordArray (constructorSchema c)) d) Row).
Qed.
Lemma links m t h : Frame m t ->
  option_map link (physicalNameView t h) = option_map link (physicalNameView m h).
Proof.
  intro Keep. unfold physicalNameView. cbv zeta.
  rewrite (proj2 Keep (W 1) (or_introl eq_refl)).
  pose proof (handle_tier_bound NameKind (decode h)) as Small.
  destruct (U h <? hmodulus);[|reflexivity].
  destruct (negb (isWide (@decode NameKind h)) &&
    ((tier (@decode NameKind h) =? 0) || negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0))));
    [|reflexivity].
  unfold physicalNameNode.
  rewrite (count_same _ _ CAnon _ Keep (or_introl eq_refl) Small),
    (count_same _ _ CStr _ Keep (or_intror (or_introl eq_refl)) Small),
    (count_same _ _ CNum _ Keep (or_intror (or_intror (or_introl eq_refl))) Small).
  rewrite (parent_same _ _ CStr _ _ Keep (or_intror (or_introl eq_refl))),
    (parent_same _ _ CNum _ _ Keep (or_intror (or_intror (or_introl eq_refl)))).
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma finite m t : Frame m t -> forall fuel h n,
  denoteMemoryName m fuel h = Some n -> exists n', denoteMemoryName t fuel h = Some n'.
Proof.
  intro Keep. induction fuel as [|fuel IH];intros h n Read;[discriminate|].
  cbn [denoteMemoryName] in Read |- *. pose proof (links m t h Keep) as Eq.
  destruct (physicalNameView m h) as [[|p bytes|p num]|];try discriminate Read;
    destruct (physicalNameView t h) as [[|q bytes'|q num']|];
    cbn [option_map link] in Eq;try discriminate Eq.
  { eexists;reflexivity. }
  all: injection Eq as Same;subst q;
    destruct (denoteMemoryName m fuel p) as [v|] eqn:Parent;[|discriminate Read];
    destruct (IH _ _ Parent) as [v' Found];rewrite Found;eexists;reflexivity.
Qed.
Definition Readable m n := exists nf name, denoteMemorySyntaxName m nf n = Some name.
Lemma readable m t n : Frame m t -> Readable m n -> Readable t n.
Proof.
  intros Keep (nf & name & Read). unfold denoteMemorySyntaxName in Read.
  destruct (denoteMemoryName m nf n) as [v|] eqn:Tree;[|discriminate].
  destruct (finite m t Keep _ _ _ Tree) as [x OkTree].
  exists nf. unfold denoteMemorySyntaxName. rewrite OkTree. eexists;reflexivity.
Qed.
End AguaLPendingNameFrame.
