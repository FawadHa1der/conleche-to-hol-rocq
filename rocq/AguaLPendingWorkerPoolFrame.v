(** The pool arithmetic and list routines can reach lit_push and
    ls_push. They cannot touch the five level tables or their metadata,
    the name tables, or the control cells that these tables use.
    Name observations require only bytes of actual live strings. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBcePostContract AguaLBcePost
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameStoreObservation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNamePoolBytes AguaLArenaNameNumberRelation AguaLArenaLevelStores
  AguaLArenaNameLevelInvariant AguaLPendingGraphState AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerReadback
  AguaCheckerSourceProgram AguaLPendingWorkerNames.
Import ListNotations X64Words AguaL AguaLBcePostContract AguaLBcePost
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameStoreObservation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNamePoolBytes AguaLArenaNameNumberRelation AguaLArenaLevelStores
  AguaLArenaNameLevelInvariant AguaLPendingGraphState AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolFrame.
Local Notation P := AguaCheckerSourceProgram.

Definition below f := pool f || existsb (String.eqb f)
  ["add_carry";"div_add";"div_shl1";"div_step";"div_sub";"intern_lit";"intern_ls";
   "limbs_eq";"lit_find";"lit_hash";"lit_match";"lit_push";"ls_find";"ls_match";
   "ls_push";"mac_hi";"nat_add_lit";"nat_limb";"nat_trim";"spn_pool";"sub_borrow"].
Definition fixed c := match c with CLit | CLevels => false | _ => true end.
Definition allRead c b :=
  let a := constructorSchema c in
  arraySafeb (recordArray a) below b && arraySafeb (slotArray a) below b &&
  controlSafeb (add (countAddress a) (W 0)) below b &&
  controlSafeb (add (countAddress a) (W 1)) below b.
Definition guards b :=
  controlSafeb (W 62) below b && controlSafeb (W 1) below b &&
  arraySafeb 55 below b && arraySafeb 56 below b && arraySafeb 57 below b &&
  forallb (fun c => negb (fixed c) || allRead c b) allConstructors.
Definition verifies (p : program) := forallb (fun e =>
  negb (below (fst e)) || guards (body (snd e))) p.
Lemma verified : verifies P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked_body p : verifies p = true ->
  forall f fd, below f = true -> lookup p f = Some fd -> guards (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Allowed Find; [discriminate|].
  cbn [verifies forallb fst snd] in Program.
  apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as E. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail _ _ Allowed Find).
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U add.
Definition Frames m t :=
  (forall c, fixed c = true -> StoreReadFrame (constructorSchema c) m t) /\
  (forall u, words t (tierA 55 u) = words m (tierA 55 u)) /\
  (forall u, words t (tierA 56 u) = words m (tierA 56 u)) /\
  (forall u, words t (tierA 57 u) = words m (tierA 57 u)).
Lemma frame k f args s vs t :
  pool f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Frames (heap s) (heap t).
Proof.
  intros Included Run. assert (Allowed : below f = true) by (unfold below; now rewrite Included).
  assert (Facts : forall g fd, below g = true -> lookup P g = Some fd ->
    ((((controlSafeb (W 62) below (body fd) = true /\ controlSafeb (W 1) below (body fd) = true) /\
      arraySafeb 55 below (body fd) = true) /\ arraySafeb 56 below (body fd) = true) /\
      arraySafeb 57 below (body fd) = true) /\
      forall c, fixed c = true -> allRead c (body fd) = true).
  { intros g fd A Find. pose proof (checked_body _ verified _ _ A Find) as Safe.
    unfold guards in Safe. apply andb_true_iff in Safe as [First More].
    split; [now rewrite !andb_true_iff in First|]. intros c Good.
    apply forallb_forall with (x:=c) in More; [|apply constructor_list_complete].
    rewrite Good in More. exact More. }
  split; [|split; [|split]].
  - intros c Good.
    assert (Store : forall g fd, below g = true -> lookup P g = Some fd ->
      ((arraySafeb (recordArray (constructorSchema c)) below (body fd) = true /\
        arraySafeb (slotArray (constructorSchema c)) below (body fd) = true) /\
       controlSafeb (add (countAddress (constructorSchema c)) (W 0)) below (body fd) = true) /\
       controlSafeb (add (countAddress (constructorSchema c)) (W 1)) below (body fd) = true).
    { intros g fd A Find. pose proof (proj2 (Facts _ _ A Find) c Good) as Read.
      unfold allRead in Read. now rewrite !andb_true_iff in Read. }
    constructor.
    + exact (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _ (@fsound_exec P k) Run)) _).
    + exact (call_control_preserved (W 62) below P k f _ _ _ _
        (fun g fd A L => proj1 (proj1 (proj1 (proj1 (proj1 (Facts g fd A L)))))) Allowed Run).
    + exact (call_control_preserved (W 1) below P k f _ _ _ _
        (fun g fd A L => proj2 (proj1 (proj1 (proj1 (proj1 (Facts g fd A L)))))) Allowed Run).
    + intros u Small. destruct (tier_small_cases _ Small) as [->| ->].
      * exact (call_control_preserved (add (countAddress (constructorSchema c)) (W 0))
          below P k f _ _ _ _ (fun g fd A L => proj2 (proj1 (Store g fd A L))) Allowed Run).
      * exact (call_control_preserved (add (countAddress (constructorSchema c)) (W 1))
          below P k f _ _ _ _ (fun g fd A L => proj2 (Store g fd A L)) Allowed Run).
    + intro u. split.
      * exact (call_array_preserved (recordArray (constructorSchema c)) below P k f _ _ _ _
          (fun g fd A L => proj1 (proj1 (proj1 (Store g fd A L)))) Allowed Run
          (tierA (recordArray (constructorSchema c)) u) eq_refl).
      * exact (call_array_preserved (slotArray (constructorSchema c)) below P k f _ _ _ _
          (fun g fd A L => proj2 (proj1 (proj1 (Store g fd A L)))) Allowed Run
          (tierA (slotArray (constructorSchema c)) u) eq_refl).
  - intro u. exact (call_array_preserved 55 below P k f _ _ _ _
      (fun g fd A L => proj2 (proj1 (proj1 (proj1 (Facts g fd A L))))) Allowed Run
      (tierA 55 u) eq_refl).
  - intro u. exact (call_array_preserved 56 below P k f _ _ _ _
      (fun g fd A L => proj2 (proj1 (proj1 (Facts g fd A L)))) Allowed Run
      (tierA 56 u) eq_refl).
  - intro u. exact (call_array_preserved 57 below P k f _ _ _ _
      (fun g fd A L => proj2 (proj1 (Facts g fd A L))) Allowed Run (tierA 57 u) eq_refl).
Qed.

Definition StringsStable m t := forall u i, U u < 2 ->
  U i < U (count (constructorSchema CStr) m u) ->
  namePoolBytes t (field (constructorSchema CStr) m u i (W 1))
    (field (constructorSchema CStr) m u i (W 2)) =
  namePoolBytes m (field (constructorSchema CStr) m u i (W 1))
    (field (constructorSchema CStr) m u i (W 2)).
Theorem names graph m t :
  Frames m t -> StringsStable m t -> NameStores graph m -> NameStores graph t.
Proof.
  intros [Frame _] Str [_ [Anon [Strings Numbers]]].
  pose proof (Frame CStr eq_refl) as S. pose proof (Frame CNum eq_refl) as N.
  apply name_stores_join.
  - eapply read_framed_nullary_store; [exact (Frame CAnon eq_refl)|exact Anon].
  - eapply AguaLPendingWorkerNames.live_store; [exact S| | | |exact Strings].
    + intros u i key Small Live.
      unfold NameStringConsRecord,NameStringRecord.
      rewrite !(read_framed_field (constructorSchema CStr) m t u i _ S),
        (Str u i Small Live). trivial.
    + intros u i. unfold nameStringStoredHash. rewrite (read_framed_field _ _ _ _ _ _ S). reflexivity.
    + intros u i key. unfold nameStringStoredHash. rewrite (read_framed_field _ _ _ _ _ _ S). trivial.
  - eapply read_framed_store; [exact N| | | |exact Numbers].
    + intros u i key. unfold NameNumberRecord. rewrite !(read_framed_field _ _ _ _ _ _ N). trivial.
    + intros u i. unfold nameNumberHash. rewrite (read_framed_field _ _ _ _ _ _ N). reflexivity.
    + intros u i key. unfold nameNumberHash. rewrite (read_framed_field _ _ _ _ _ _ N). trivial.
Qed.

Lemma levels graph m t : Frames m t -> LevelStores graph m -> LevelStores graph t.
Proof.
  intros [F [A [B C]]] [Zero [Succ [Max [IMax Param]]]].
  split; [eapply read_framed_nullary_store; [exact (F CZero eq_refl)|exact Zero]|].
  split; [eapply read_framed_word_column; [exact (F CSucc eq_refl)|exact A|exact Succ]|].
  split; [eapply read_framed_packed_column; [exact (F CMax eq_refl)|exact B|exact Max]|].
  split; [eapply read_framed_packed_column; [exact (F CIMax eq_refl)|exact C|exact IMax]|].
  eapply read_framed_word_store; [exact (F CParam eq_refl)|exact Param].
Qed.

Definition PoolReads m t := StringsStable m t /\ ListStable m t /\ Valid t /\ ExprStable m t.
Theorem preserved k f args s vs t :
  pool f = true -> invoke P (exec P k) f args s = Ok (vs,t) ->
  PoolReads (heap s) (heap t) -> forall y, Observed y (heap s) -> Advance y (heap t).
Proof.
  intros Member Run (Str & Lists & Tags & Expr) y [[N L Inv] [U E]].
  pose proof (frame _ _ _ _ _ _ Member Run) as F.
  destruct (list_grow _ _ _ U Lists) as (us & SeenLists & NextLists).
  destruct (expr_grow _ _ _ E Tags Expr) as (e & SeenExpr & NextExpr).
  exists (Graphs (ng y) (lg y) us e). split.
  - split; [constructor|exact (conj SeenLists SeenExpr)].
    + exact (names _ _ _ F Str N).
    + exact (levels _ _ _ F L).
    + exact Inv.
  - exact (conj (fun _ _ V => V) (conj (fun _ _ _ V => V) (conj NextLists NextExpr))).
Qed.
End AguaLPendingWorkerPoolFrame.
Print Assumptions AguaLPendingWorkerPoolFrame.verified
  AguaLPendingWorkerPoolFrame.frame AguaLPendingWorkerPoolFrame.preserved.
