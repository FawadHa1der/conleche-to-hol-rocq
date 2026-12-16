(** Localize graph work in the named block guard, declaration dispatch
    and both promotion branches. All residuals are attached to actual
    source paths, evaluated arguments, successful calls and entry heaps. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLReadOnlyCalls
  AguaLHoistFrame AguaLArenaMemory AguaLErecCiWrites AguaLArenaLevelScratchInvariant
  AguaLInstallStepGoCode AguaLInstallSelectedCall AguaLInstallBranchTrace AguaLInstallDeferred
  AguaLPendingPinGuard AguaLPendingGraphState AguaLPendingGraphBefore AguaLPendingGraphPromote
  AguaLPendingGraphPath AguaLPendingGraphCanon AguaLPendingGraphDeferred
  AguaCheckerSourceProgram AguaCheckerInstallStepGoEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLReadOnlyCalls
  AguaLHoistFrame AguaLArenaMemory AguaLErecCiWrites AguaLArenaLevelScratchInvariant
  AguaLInstallSelectedCall AguaLInstallBranchTrace
  AguaLPendingPinGuard AguaLPendingGraphState AguaLPendingGraphPromote AguaLPendingGraphPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphDispatch.
Local Notation P := AguaCheckerSourceProgram.

Definition romOrdinary name := existsb (String.eqb name)
  (match String.length name with
   | 6%nat => ["rci_ci";"rci_cv"]
   | 7%nat => ["rom_u64"]
   | 8%nat => ["iw_alloc";"rci_caps";"rci_rule";"rci_slot"]
   | 9%nat => ["rci_block";"rci_fresh"]
   | 10%nat => ["erec_alloc";"rset_clear"]
   | 11%nat => ["rci_lvls_to";"rci_name_sl";"rom_and_pin"]
   | 12%nat => ["rci_block_to";"rci_names_to";"rci_rules_to";"rom_exprs_to"]
   | _ => [] end).
Definition rom := Domain romOrdinary
  (fun f _ => existsb (String.eqb f) ["rom_name";"rom_level";"rom_expr"]) (fun _ => false).
Lemma rom_checked : check rom P = true.
Proof. vm_compute. reflexivity. Qed.
Definition immediateOrdinary name := existsb (String.eqb name)
  ["check_decl";"dind_copy";"erec_alloc";"ind_block_to_erec";"ind_copy_go";
   "ind_rec_copy"].
Definition immediate := Domain immediateOrdinary
  (fun f _ => existsb (String.eqb f) ["check_decl_axiom";"check_decl_defn";"check_decl_opaque";"check_decl_quot";"check_decl_thm";"check_ind_decl"]) (fun _ => false).
Lemma immediate_checked : check immediate P = true.
Proof. vm_compute. reflexivity. Qed.
Definition promoteOrdinary name := existsb (String.eqb name)
  (match String.length name with
   | 5%nat => ["cv_rd";"cv_wr";"pe_at";"pl_at";
       "pn_at";"ps_at";"vg_rd";"vg_wr"]
   | 6%nat => ["env_ix";"pci_mk";"pe_put";"pl_put";
       "pn_put";"proj_a";"proj_b";"tbl_at";
       "tbl_ix"]
   | 7%nat => ["caps_wr";"erec_cp";"pci_ind";"pci_rec";
       "pe_find";"pl_find";"pn_find";"proj_wr";
       "rule_wr";"tbl_cnt";"tbl_put"]
   | 8%nat => ["erec_rd1";"erec_rd2";"erec_rd3";"erec_rd4";
       "erec_rd5";"erec_wr1";"erec_wr2";"erec_wr3";
       "erec_wr4";"erec_wr5";"pci_ctor";"pci_defn";
       "pe_clear";"pl_clear";"pn_clear"]
   | 9%nat => ["env_erase";"pci_plain";"pls_clear";"promote_e";
       "promote_l";"promote_n";"rec_block"]
   | 10%nat => ["caps_parts";"erec_alloc";"promote_ci";"promote_cv";
       "promote_vg"]
   | 11%nat => ["env_row_set";"promote_new";"tbl_row_set"]
   | 12%nat => ["promote_caps";"promote_fire";"promote_rule"]
   | 13%nat => ["promote_clear";"promote_rules";"promote_slice"]
   | 14%nat => ["index_promoted";"promote_e_list";"promote_l_list";"promote_n_list"]
   | 15%nat => ["erase_installed";"promote_ci_list"]
   | 18%nat => ["promote_new_consts";"promote_new_tables";"promote_proj_table"]
   | 19%nat => ["promote_proj_tables"]
   | 21%nat => ["index_promoted_tables"]
   | 22%nat => ["erase_installed_tables"]
   | _ => [] end).
Definition promote := Domain promoteOrdinary
  (fun f _ => existsb (String.eqb f) ["pn_arm";"pl_arm";"pe_arm"]) (fun _ => false).
Lemma promote_checked : check promote P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec run W U add mul.

Definition SiteCalls spec Inv root fuel args s :=
  Leaves spec Inv root fuel args (heap s).

Lemma open_stable x m t : HoistFrame m t -> Opened x m -> Opened x t.
Proof.
  intros Frame (y & Now & Rest). exists y.
  exact (conj (AguaLPendingGraphPath.preserve _ _ _ Frame Now) Rest).
Qed.

(** All canonical comparison work is handled by comparison. The named
    ROM reader needs only its calls to rom_expr, rom_level and rom_name. *)
Definition NamedCalls x fuel i m :=
  forall k start blocks packed table ready values pinned args answers last,
    fuel = Datatypes.S k -> declWord m i 1 = W 6 -> declWord m i 5 = W 2 ->
    Named k i m (heap last) -> heap start = m ->
    invoke P (exec P k) "ind_block_to_erec" [i] start = Ok (blocks,packed) ->
    invoke P (exec P k) "er_to_iw" [hd (W 0) blocks;hd (W 0) (tl blocks)]
      (setLocs packed [7%nat;8%nat] blocks) = Ok (table,ready) ->
    invoke P (exec P k) "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table) =
      Ok (values,pinned) ->
    invoke P (exec P k) "canon_eq_list" args (setLocs pinned [11%nat;12%nat] values) =
      Ok (answers,last) ->
    Observed x (heap ready) -> Closed x ->
    SiteCalls rom (Grown x) "rom_and_pin" k [] (setLocs ready [9%nat;10%nat] table).

Lemma writes x fuel i m :
  NamedCalls x fuel i m -> AguaLPendingGraphBefore.Writes x fuel i m.
Proof.
  intro Needed. apply AguaLPendingGraphBefore.suffix.
  intros k start blocks packed table ready values pinned args answers last
    Depth Tag Kind Trace At Copy Convert Decode Compare Before Off.
  pose proof (Needed k start blocks packed table ready values pinned args answers last
    Depth Tag Kind Trace At Copy Convert Decode Compare Before Off) as Sites.
  apply (AguaLPendingGraphCanon.comparison _ _ _ _ _ _ Compare).
  assert (Init : Grown x (heap ready)).
  { exists x. exact (conj Before (conj Off (AguaLPendingGraphState.refl _))). }
  refine (AguaLPendingGraphPath.call rom (Grown x) "rom_and_pin" k [] (heap ready)
    rom_checked (AguaLPendingGraphCanon.stable x) _ Sites
    (setLocs ready [9%nat;10%nat] table) values pinned eq_refl eq_refl Init Decode).
  intros s test AtEntry Test Bad. discriminate Bad.
Qed.

Lemma promote_call x k name args s :
  promoteOrdinary name = true ->
  (forall replies t, Opened x (heap s) ->
    invoke P (exec P k) name args s = Ok (replies,t) ->
    SiteCalls promote (Opened x) name k args s) ->
  Promotes x k name args s.
Proof.
  intros Allowed Sites vs t Before Run.
  refine (AguaLPendingGraphPath.call promote (Opened x) name k args (heap s)
    promote_checked (open_stable x) _ (Sites _ _ Before Run)
    s vs t Allowed eq_refl Before Run).
  intros u test AtEntry Test Bad. discriminate Bad.
Qed.

Lemma pin_heap k s start ci code defer :
  Branch P k "pin_in" s start ci code defer -> heap start = heap s.
Proof.
  intro Trace. destruct Trace; try reflexivity.
  all: match goal with
  | Call : invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram ?budget) "pin_in" ?arguments ?entry = Ok (?values,?called) |- _ =>
      pose proof (read_only_call AguaLInstallDeferred.pinOnly P budget "pin_in"
        arguments entry values called (read_only_program_closed _ _ AguaLInstallDeferred.pin_readonly)
        eq_refl Call) as Same; rewrite Same; reflexivity
  end.
Qed.

(** No obligation arises on the deferred branch. On the immediate
    branch, the reset, the optional pin scan and the block copy have
    already been removed from the list of effects to prove. *)
Definition ImmediateCalls x fuel i v s vs t :=
  forall k rv reset tag raw ci code start answers called,
    let entry := setLoc (setLoc (setLocs reset [6%nat] rv) 2 tag) 3
      (evalBin BAnd raw (W 4294967295)) in
    fuel = Datatypes.S k ->
    invoke P (exec P k) "iw_reset" [] (State (heap s) (localsInit [i;v])) = Ok (rv,reset) ->
    ld64 (heap reset) (tier0 67) (add (W 1) (mul (W 8) i)) = Ok tag ->
    ld64 (heap reset) (tier0 67) (add (W 2) (mul (W 8) i)) = Ok raw ->
    Branch P k "pin_in" entry start ci code false -> heap start = heap reset ->
    invoke P (exec P k) "check_decl" [i;v] start = Ok (answers,called) ->
    vs = [hd (W 0) answers;W 0;W 0] -> heap t = heap called ->
    Opened x (heap start) -> SiteCalls immediate (Opened x) "check_decl" k [i;v] start.

Theorem dispatch x fuel i v s vs t :
  Opened x (heap s) ->
  ImmediateCalls x fuel i v s vs t ->
  invoke P (exec P fuel) "install_step_go" [i;v] s = Ok (vs,t) ->
  Opened x (heap t).
Proof.
  intros (y & StateAt & Children & Grow) Needed Run.
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Run)
    as (k & rv & reset & tag & raw & sig & last & Depth & Reset & Tag & Name & Body & Values & Final).
  pose proof (AguaLPendingGraphDeferred.preserve y "iw_reset" _ _ _ _ _
    eq_refl Reset StateAt) as AfterReset.
  set (entry := setLoc (setLoc (setLocs reset [6%nat] rv) 2 tag) 3
    (evalBin BAnd raw (W 4294967295))) in *.
  destruct (AguaLInstallBranchTrace.execution P k "pin_in" "check_decl" "install_value"
    entry sig last Body) as (start & ci & code & defer & Trace & Selected).
  assert (Same : heap start = heap reset) by exact (pin_heap _ _ _ _ _ _ Trace).
  assert (Here : Observed y (heap start)) by (rewrite Same; exact AfterReset).
  destruct defer.
  - destruct Selected as (answers & called & Call & Signal & End).
    rewrite Final, End. exists y.
    exact (conj (AguaLPendingGraphDeferred.install _ _ _ _ _ _ _ _ _ Call Here)
      (conj Children Grow)).
  - destruct Selected as (answers & called & Call & Signal & End).
    destruct (branch_arguments _ _ _ _ _ _ _ _ Trace) as [Index View].
    pose proof (@invoke_locals _ _ _ _ _ _ _ Reset) as Locals.
    unfold entry in Index,View.
    cbn [setLoc setLocs locals Nat.eqb hd tl] in Index,View.
    rewrite Locals in Index,View. rewrite Index, View in Call.
    change (invoke P (exec P k) "check_decl" [i;v] start = Ok (answers,called)) in Call.
    assert (Current : Opened x (heap start)).
    { exists y. exact (conj Here (conj Children Grow)). }
    assert (Result : vs = [hd (W 0) answers;W 0;W 0]) by (rewrite Values,Signal;reflexivity).
    assert (Exit : heap t = heap called) by (rewrite Final,End;reflexivity).
    pose proof (Needed k rv reset tag raw ci code start answers called Depth Reset
      Tag Name Trace Same Call Result Exit Current) as Sites.
    rewrite Exit.
    refine (AguaLPendingGraphPath.call immediate (Opened x) "check_decl" k [i;v] (heap start)
      immediate_checked (open_stable x) _ Sites start answers called eq_refl eq_refl Current Call).
    intros u test AtEntry Test Bad. discriminate Bad.
Qed.
End AguaLPendingGraphDispatch.
Print Assumptions AguaLPendingGraphDispatch.rom_checked AguaLPendingGraphDispatch.immediate_checked
  AguaLPendingGraphDispatch.promote_checked AguaLPendingGraphDispatch.writes
  AguaLPendingGraphDispatch.promote_call AguaLPendingGraphDispatch.dispatch.
