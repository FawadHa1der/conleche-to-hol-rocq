(** The literal and_pin_ok can touch EREC only for one tag, one
    field-5 value and a positive and_block_named result. The two
    intervening writers run at identical fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLReadOnlyCalls
  AguaLErecProtection AguaLErecProtectionCalls AguaLErecCiWrites AguaLFrontIdGet
  AguaLPendingDecode AguaCheckerSourceProgram AguaCheckerSourcePart000.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLErecProtection AguaLErecProtectionCalls AguaLErecCiWrites AguaLFrontIdGet
  AguaLPendingDecode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinGuard.

Definition stable name := existsb (String.eqb name)
  ["and_block_named";"b_eq";"canon_ctx";"canon_eq_list";"canon_expr_eq";
   "canon_level_eq";"canon_level_list_eq";"canon_levels_eq";"canon_name_map";"canon_names";
   "canon_names_go";"canon_rules_eq";"ci_canon_defn";"ci_canon_eq";"ci_canon_rec";
   "cv_canon_eq";"cv_lps";"e_view";"er_copy";"er_sl_at";
   "er_sl_eq";"er_to_iw";"hint_eq";"intern_nanon";"intern_nnum";
   "iw_alloc";"iw_copy";"ls_node";"lv_node";"nanon_find";
   "nanon_push";"nnum_find";"nnum_push";"pool_copy";"rci_fresh";
   "rci_slot";"rom_u64";"rset_clear";"rule_eq_a";"rule_eq_b";
   "rule_eq_but_rhs";"sl_cons";"sl_find";"sl_getd";"view_ls"].

Lemma stable_checked : programCheck stable AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Definition field (n : Z) :=
  Ld64 67 (Binary BAdd (Const (W n)) (Binary BMul (Const (W 8)) (Var 0))).
Definition simple :=
  Seq (Assign 1 (Binary BAnd (field 2) (Const (W 4294967295))))
  (Seq (Ite (COr (Compare AguaL.Eq (Var 1) (Ld64 128 (Const (W 12))))
            (COr (Compare AguaL.Eq (Var 1) (Ld64 128 (Const (W 49))))
                 (Compare AguaL.Eq (Var 1) (Ld64 128 (Const (W 50))))))
        (Return [Const (W 0)]) Skip) (Return [Const (W 1)])).
Definition compareBlock :=
  Seq (Call [7%nat;8%nat] "ind_block_to_erec" [Var 0])
  (Seq (Call [9%nat;10%nat] "er_to_iw" [Var 7;Var 8])
  (Seq (Call [11%nat;12%nat] "rom_and_pin" [])
  (Seq (Call [13%nat] "canon_eq_list" [Var 9;Var 10;Var 11;Var 12])
       (Return [Var 13])))).
Definition block :=
  Seq (Assign 3 (field 3))
  (Seq (Assign 4 (field 4))
  (Seq (Call [5%nat] "and_block_named" [Var 3;Var 4])
  (Seq (Ite (Compare AguaL.Eq (Var 5) (Const (W 0))) (Return [Const (W 1)]) Skip)
  (Seq (Assign 6 (field 5))
  (Seq (Ite (Compare AguaL.Ne (Var 6) (Const (W 2))) (Return [Const (W 0)]) Skip)
       compareBlock))))).
Definition guardBody :=
  Seq (Ite (Compare AguaL.Eq (Ld64 128 (Const (W 0))) (Const (W 0)))
           (Stop (Const (W 588))) Skip)
  (Seq (Assign 2 (field 1))
  (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 6))) block Skip) simple)).

Lemma lookup_guard :
  lookup AguaCheckerSourceProgram "and_pin_ok" = Some (FunDecl 1 14 guardBody).
Proof. change (lookup AguaCheckerSourceProgram "and_pin_ok" = Some AguaCheckerSourceFn0020).
  reflexivity. Qed.

Definition namedOnly name := String.eqb name "and_block_named".
Lemma named_checked :
  AguaLReadOnlyCalls.readOnlyProgramb namedOnly AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke W U X64Words.eqb add mul ld64.

Lemma preserved name k args s values t :
  stable name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  erecP (heap t) = erecP (heap s).
Proof.
  intros Safe Call.
  destruct (protected_call stable AguaCheckerSourceProgram k name args s values t
    (checked_closed _ _ stable_checked) Safe Call) as [Words Top].
  unfold erecP, erecTop. rewrite Words, Top. reflexivity.
Qed.

Lemma simple_pool k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) simple s = Ok (sig,t) ->
  erecP (heap t) = erecP (heap s).
Proof.
  intro Run. pose proof (checked_closed _ _ stable_checked) as Closed.
  destruct (protected_step stable AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    Closed (protected_exec _ _ Closed k) simple s sig t eq_refl Run) as [Words Top].
  unfold erecP, erecTop. rewrite Words, Top. reflexivity.
Qed.

Definition Writers k i s t :=
  exists blocks packed table ready rom pinned args answers last,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "ind_block_to_erec" [i] s = Ok (blocks,packed) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "er_to_iw" [hd (W 0) blocks;hd (W 0) (tl blocks)]
      (setLocs packed [7%nat;8%nat] blocks) = Ok (table,ready) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table) = Ok (rom,pinned) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "canon_eq_list" args (setLocs pinned [11%nat;12%nat] rom) = Ok (answers,last) /\
    t = heap last /\
    erecP (heap ready) = erecP (heap packed) /\ erecP t = erecP (heap pinned).

Local Opaque simple.
Lemma writers k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (Seq compareBlock simple) s = Ok (sig,t) ->
  Writers k (locals s 0%nat) s (heap t).
Proof.
  intro Run. cbn [compareBlock step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "ind_block_to_erec" [locals s 0%nat] s) as [[blocks packed]|err] eqn:Ind;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  set (copier := setLocs packed [7%nat;8%nat] blocks) in *.
  assert (Seven : locals copier 7 = hd (W 0) blocks) by reflexivity.
  assert (Eight : locals copier 8 = hd (W 0) (tl blocks)) by reflexivity.
  rewrite Seven, Eight in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "er_to_iw" [hd (W 0) blocks; hd (W 0) (tl blocks)]
    copier) as [[table ready]|err] eqn:Copy;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table)) as [[rom pinned]|err] eqn:Rom;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  set (site := setLocs pinned [11%nat;12%nat] rom) in *.
  set (args := [locals site 9%nat;locals site 10%nat;locals site 11%nat;locals site 12%nat]) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "canon_eq_list" args site) as [[answers last]|err] eqn:Canon;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  injection Run as Signal Final. subst t.
  exists blocks,packed,table,ready,rom,pinned,args,answers,last.
  split; [exact Ind|]. split; [exact Copy|]. split; [exact Rom|]. split; [exact Canon|].
  split; [reflexivity|]. split.
  - exact (preserved "er_to_iw" _ _ _ _ _ eq_refl Copy).
  - exact (preserved "canon_eq_list" _ _ _ _ _ eq_refl Canon).
Qed.

Local Opaque compareBlock.
Definition Named k i m t :=
  exists off len named results start,
    ld64 m (tier0 67) (add (W 3) (mul (W 8) i)) = Ok off /\
    ld64 m (tier0 67) (add (W 4) (mul (W 8) i)) = Ok len /\
    heap named = m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_block_named" [off;len] named = Ok (results,named) /\
    hd (W 0) results <> W 0 /\
    ld64 m (tier0 67) (add (W 5) (mul (W 8) i)) = Ok (W 2) /\
    heap start = m /\ Writers k i start t.

Lemma named k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (Seq block simple) s = Ok (sig,t) ->
  heap t = heap s \/ Named k (locals s 0%nat) (heap s) (heap t).
Proof.
  intro Run. cbn [block field step evalArgs evalE evalBin bind] in Run.
  destruct (ld64 (heap s) (tier0 67) (add (W 3) (mul (W 8) (locals s 0%nat))))
    as [off|err] eqn:Off;
    cbn [step evalArgs evalE evalBin bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  destruct (ld64 (heap s) (tier0 67) (add (W 4) (mul (W 8) (locals s 0%nat))))
    as [len|err] eqn:Len;
    cbn [step evalArgs evalE bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  set (site := setLoc (setLoc s 3 off) 4 len) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "and_block_named" [off;len] site) as [[results next]|err] eqn:Name;
    cbn [bind] in Run; [|discriminate].
  pose proof (AguaLReadOnlyCalls.read_only_call namedOnly AguaCheckerSourceProgram k
    "and_block_named" _ _ _ _ (AguaLReadOnlyCalls.read_only_program_closed _ _ named_checked)
    eq_refl Name) as Same. subst next.
  set (checked := setLocs site [5%nat] results) in *.
  assert (Five : locals checked 5 = hd (W 0) results) by reflexivity.
  assert (Zero : locals checked 0 = locals s 0) by reflexivity.
  assert (Heap : heap checked = heap s) by reflexivity.
  cbn [step evalC evalE evalCmp bind] in Run. rewrite Five in Run.
  destruct (X64Words.eqb (hd (W 0) results) (W 0)) eqn:Seen;
    cbn [step evalArgs evalE evalBin bind] in Run.
  - injection Run as Signal Final. subst t. left. exact Heap.
  - rewrite Heap, Zero in Run.
    destruct (ld64 (heap s) (tier0 67) (add (W 5) (mul (W 8) (locals s 0%nat))))
      as [kind|err] eqn:Kind;
      cbn [step evalC evalE evalCmp bind setLoc locals Nat.eqb] in Run; [|discriminate].
    destruct (X64Words.eqb kind (W 2)) eqn:TypeTest;
      cbn [negb step evalArgs evalE bind] in Run.
    + apply X64Words.eqb_spec in TypeTest. subst kind. right.
      exists off,len,site,results,(setLoc checked 6 (W 2)).
      split; [exact Off|]. split; [exact Len|]. split; [reflexivity|].
      split; [exact Name|]. split; [exact (proj1 (X64Words.eqb_false _ _) Seen)|].
      split; [exact Kind|]. split; [reflexivity|].
      exact (writers k (setLoc checked 6 (W 2)) sig t Run).
    + injection Run as Signal Final. subst t. left. exact Heap.
Qed.

Local Opaque block.
Theorem guard fuel i s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  erecP (heap t) = erecP (heap s) \/
  exists k, fuel = Datatypes.S k /\
    declWord (heap s) i 1 = W 6 /\ declWord (heap s) i 5 = W 2 /\
    Named k i (heap s) (heap t).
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
  - destruct (named k site sig last Run) as [Unchanged|Case].
    + left. rewrite Final. change (erecP (heap last) = erecP (heap s)).
      rewrite Unchanged. reflexivity.
    + right. exists k. split; [reflexivity|].
      apply X64Words.eqb_spec in Six.
      split; [exact (eq_trans (front_id_ld64 _ _ _ _ Tag) Six)|].
      change (Named k i (heap s) (heap last)) in Case.
      split; [|rewrite Final; exact Case].
      destruct Case as (off & len & start & replies & first & Off & Len & Start &
        Name & Seen & Kind & Before & Calls).
      exact (front_id_ld64 _ _ _ _ Kind).
  - left. rewrite Final. exact (simple_pool k site sig last Run).
Qed.

Theorem ordinary fuel i s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  (declWord (heap s) i 1 <> W 6 \/ declWord (heap s) i 5 <> W 2) ->
  erecP (heap t) = erecP (heap s).
Proof.
  intros Run Other. destruct (guard _ _ _ _ _ Run) as [Same|(_ & _ & Tag & Kind & _)].
  - exact Same.
  - destruct Other as [No|No]; contradiction.
Qed.
End AguaLPendingPinGuard.
Print Assumptions AguaLPendingPinGuard.guard.
Print Assumptions AguaLPendingPinGuard.ordinary.
