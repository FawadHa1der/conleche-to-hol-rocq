(** Installation enters scratch only after the pin guard, table count
    and cache flush.  The guard is read-only except on the named block
    comparison, which can intern ROM terms and canonical names. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLHeapReadOnly AguaLHoistFrame AguaLHoistEffects AguaLErecCiWrites
  AguaLFrontIdGet AguaLPendingPinGuard AguaLPendingGraphState AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLHeapReadOnly AguaLHoistFrame AguaLHoistEffects AguaLErecCiWrites
  AguaLFrontIdGet AguaLPendingPinGuard AguaLPendingGraphState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphBefore.

(** These call closures touch only EREC, IW and high control cells.
    In particular, cache clears neither reset the arena nor its epoch. *)
Definition safe name := existsb (String.eqb name)
  ["tbl_cnt";"flush_caches";"wc_clear";"wk_clear";"wh_clear";"in_clear";
   "io_clear";"de_clear";"ct_clear";"cv_clear";"rr_clear";"lq_clear";"lsq_clear";
   "ind_block_to_erec";"ind_copy_go";"ind_rec_copy";"dind_copy";"erec_alloc";
   "er_to_iw";"er_copy";"iw_alloc"].

Lemma checked : hoistProgramSafeb safe AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke W U X64Words.eqb add mul ld64.

Lemma framed name k args s values t x :
  safe name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof.
  intros Allowed Call.
  pose proof (proj2 (hoist_invoke_frame safe AguaCheckerSourceProgram name k args s values t
    (hoist_program_closed _ _ checked) Allowed Call)) as Frame.
  refine (AguaLPendingGraphState.read x (heap s) (heap t) _).
  split; [intro c; exact (AguaLHoistFrame.store c _ _ Frame)|].
  split; [|split; [|split]].
  all: intro u; apply (hoist_frame_arrays _ _ Frame);
    [cbn [arr tierA]; lia|intro Same; apply (f_equal arr) in Same; discriminate].
Qed.

Theorem keep name k args s values t x :
  (name = "tbl_cnt" \/ name = "flush_caches") ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Observed x (heap s) -> Observed x (heap t).
Proof.
  intros [->| ->].
  - exact (framed "tbl_cnt" k args s values t x eq_refl).
  - exact (framed "flush_caches" k args s values t x eq_refl).
Qed.

Lemma simple_heap k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    simple s = Ok (sig,t) -> heap t = heap s.
Proof.
  exact (heap_read_only_step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    simple s sig t eq_refl).
Qed.

Local Opaque block simple.
Theorem named_case fuel i s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  heap t = heap s \/
  exists k, fuel = Datatypes.S k /\ declWord (heap s) i 1 = W 6 /\
    declWord (heap s) i 5 = W 2 /\ Named k i (heap s) (heap t).
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lookup_guard Call)
    as (sig & last & Run & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [body guardBody field step evalC evalE evalCmp bind heap] in Run.
  destruct (ld64 (heap s) (tier0 128) (W 0)) as [pin|err];
    cbn [bind] in Run; [|discriminate].
  destruct (X64Words.eqb pin (W 0));
    cbn [step evalE evalBin bind heap locals localsInit nth] in Run; [discriminate|].
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) i)))
    as [tag|err] eqn:Tag; cbn [step evalC evalE evalCmp bind locals setLoc Nat.eqb] in Run;
    [|discriminate].
  set (site := setLoc (State (heap s) (localsInit [i])) 2 tag) in *.
  destruct (X64Words.eqb tag (W 6)) eqn:Six; cbn [bind step] in Run.
  - destruct (AguaLPendingPinGuard.named k site sig last Run) as [Unchanged|Case].
    + left. rewrite Final. exact Unchanged.
    + right. exists k. split; [reflexivity|].
      apply X64Words.eqb_spec in Six.
      split; [exact (eq_trans (front_id_ld64 _ _ _ _ Tag) Six)|].
      change (Named k i (heap s) (heap last)) in Case.
      split; [|rewrite Final; exact Case].
      destruct Case as (off & len & start & replies & first & Off & Len & Start &
        Name & Seen & Kind & Before & Calls).
      exact (front_id_ld64 _ _ _ _ Kind).
  - left. rewrite Final. exact (simple_heap k site sig last Run).
Qed.

(** Keep the actual fuel, input declaration, pre-call heap and full
    successful trace in the residual obligation. *)
Definition Writes x fuel i m :=
  forall k t, fuel = Datatypes.S k ->
    declWord m i 1 = W 6 -> declWord m i 5 = W 2 -> Named k i m t ->
    Observed x m -> Closed x -> Grown x t.

Theorem ordinary x fuel i m :
  (declWord m i 1 <> W 6 \/ declWord m i 5 <> W 2) -> Writes x fuel i m.
Proof. intros [No|No] k t Depth Tag Kind; contradiction. Qed.

(** The first two calls in [Writers] preserve all four graphs. Only
    ROM decoding and canonical comparison need an extension argument. *)
Theorem suffix x fuel i m :
  (forall k start blocks packed table ready rom pinned args answers last,
    fuel = Datatypes.S k -> declWord m i 1 = W 6 -> declWord m i 5 = W 2 ->
    Named k i m (heap last) -> heap start = m ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "ind_block_to_erec" [i] start = Ok (blocks,packed) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "er_to_iw" [hd (W 0) blocks;hd (W 0) (tl blocks)]
      (setLocs packed [7%nat;8%nat] blocks) = Ok (table,ready) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table) = Ok (rom,pinned) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "canon_eq_list" args (setLocs pinned [11%nat;12%nat] rom) = Ok (answers,last) ->
    Observed x (heap ready) -> Closed x -> Grown x (heap last)) ->
  Writes x fuel i m.
Proof.
  intros Suffix k t Depth Tag Kind Trace Before Off.
  pose proof Trace as KeepTrace.
  destruct Trace as (offset & len & named & results & start & Load & Size & Entry &
      Call & Positive & Field & At & Work).
  destruct Work as (blocks & packed & table & ready & rom & pinned & args & answers & last &
    Copy & Convert & Decode & Compare & Final & _). subst t.
  assert (Start : Observed x (heap start)) by (rewrite At; exact Before).
  pose proof (framed "ind_block_to_erec" _ _ _ _ _ x eq_refl Copy Start) as Packed.
  pose proof (framed "er_to_iw" _ _ _ _ _ x eq_refl Convert Packed) as Ready.
  exact (Suffix _ _ _ _ _ _ _ _ _ _ _ Depth Tag Kind KeepTrace At Copy Convert Decode Compare Ready Off).
Qed.

Theorem guard fuel i s values t x :
  Writes x fuel i (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  Observed x (heap s) -> Closed x -> Grown x (heap t).
Proof.
  intros Effects Run Before Off.
  destruct (named_case _ _ _ _ _ Run) as [Same|(k & Depth & Tag & Kind & Trace)].
  - rewrite Same. exists x. exact (conj Before (conj Off (AguaLPendingGraphState.refl x))).
  - exact (Effects _ _ Depth Tag Kind Trace Before Off).
Qed.

End AguaLPendingGraphBefore.
Print Assumptions AguaLPendingGraphBefore.keep
  AguaLPendingGraphBefore.named_case AguaLPendingGraphBefore.ordinary
  AguaLPendingGraphBefore.suffix AguaLPendingGraphBefore.guard.
