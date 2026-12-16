(** The real infer and whnf programs may change observable arena views
    through the interners and pool operations below. No procedure below
    such a call can reach lvl_eq_c. All other primitive writes preserve
    both tiers, pool contents and derived level columns. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLPendingGraphState
  AguaCheckerSourceProgram AguaLPendingLevelLeaves AguaLPendingPersistentCode.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLPendingGraphState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerGraphCode.
Local Notation P := AguaCheckerSourceProgram.

Module L := AguaLPendingLevelLeaves.
Module C := AguaLPendingPersistentCode.

Definition interner f := existsb (String.eqb f)
  ["intern_app";"intern_bvar";"intern_const";"intern_forall";"intern_fvar";
   "intern_imax";"intern_lam";"intern_letE";"intern_lit";"intern_ls";
   "intern_max";"intern_param";"intern_proj";"intern_sort";"intern_succ";"intern_zero"].
Definition pool f := existsb (String.eqb f)
  ["nat_add";"nat_divmod";"nat_land";"nat_lor";"nat_mul";"nat_pow";"nat_pred_lit";
   "nat_shl";"nat_shr";"nat_sub";"nat_succ_lit";"nat_xor";"rom_lit";"spn_ls";"str_ls1"].
Definition leaf f := interner f || pool f.
Definition internal f := C.push f || existsb (String.eqb f)
  ["div_add";"div_shl1";"div_step";"div_sub";"spn_pool"].
Definition hidden f := leaf f || internal f || existsb (String.eqb f)
  ["add_carry";"app_find";"bvar_find";"const_find";"forall_find";"fvar_find";
   "imax_find";"lam_find";"letE_find";"limbs_eq";"lit_find";"lit_hash";"lit_match";
   "ls_find";"ls_match";"mac_hi";"max_find";"nat_add_lit";"nat_limb";"nat_trim";
   "param_find";"proj_find";"sort_find";"sub_borrow";"succ_find";"zero_find"].
Definition ordinary f := C.active f && negb (leaf f || internal f).

Definition watch c a := L.Watch "" "" 0 c a.
Definition watches := List.app (map (fun c => watch c 0) allConstructors)
  [watch CSucc 55;watch CMax 56;watch CIMax 57].
Definition writes c := forallb (fun w => L.accepts w c) watches.
Fixpoint safe c := match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 _ _ _ | St32T _ _ _ _ => writes c
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f _ => ordinary f || leaf f
  | _ => false
  end.
Fixpoint silent c := match c with
  | Seq a b | Ite _ a b => silent a && silent b
  | While _ a => silent a
  | Call _ f _ => hidden f
  | _ => true
  end.

Definition check (p:program) := forallb (fun e =>
  (negb (ordinary (fst e)) || safe (body (snd e))) &&
  (negb (hidden (fst e)) || silent (body (snd e)))) p.

Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma roots : ordinary "infer" = true /\ ordinary "whnf" = true.
Proof. vm_compute. split; reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  (ordinary f = true -> safe (body fd) = true) /\
  (hidden f = true -> silent (body fd) = true).
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    apply andb_true_iff in Head as [A B]. split.
    + intro Yes. rewrite Yes in A. exact A.
    + intro Yes. rewrite Yes in B. exact B.
  - exact (IH Tail owner fd Lookup).
Qed.
Lemma leaf_hidden f : leaf f = true -> hidden f = true.
Proof. intro H. unfold hidden. rewrite H. reflexivity. Qed.
Lemma compare_visible : hidden "lvl_eq_c" = false.
Proof. reflexivity. Qed.

Lemma intact m t : (forall w, In w watches -> L.Still w m t) -> Reads m t.
Proof.
  intros Keep. assert (Tables : forall c, L.Still (watch c 0) m t).
  { intro c. apply Keep. apply in_or_app. left.
    exact (in_map (fun d => watch d 0) allConstructors c (constructor_list_complete c)). }
  split; [intro c;exact (proj1 (Tables c))|]. split; [exact (proj2 (Tables CZero))|].
  split; [|split].
  - exact (proj2 (Keep (watch CSucc 55) ltac:(apply in_or_app;right;left;reflexivity))).
  - exact (proj2 (Keep (watch CMax 56) ltac:(apply in_or_app;right;right;left;reflexivity))).
  - exact (proj2 (Keep (watch CIMax 57) ltac:(apply in_or_app;right;right;right;left;reflexivity))).
Qed.

Local Opaque AguaCheckerSourceProgram W U set64.

Lemma plain s a i e j v :
  writes (St64 a i e) = true -> evalE i s = Ok j ->
  Reads (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  intros Checked Index. apply intact. intros w InList.
  unfold writes in Checked. apply forallb_forall with (x:=w) in Checked; [|exact InList].
  exact (L.plain w s a i j v Checked Index).
Qed.

Lemma tier m a u i e x j v :
  writes (St32T a u i e) = true -> Reads m (set32 m (tierA a x) j v).
Proof.
  intro Checked. apply intact. intros w InList.
  unfold writes in Checked. apply forallb_forall with (x:=w) in Checked; [|exact InList].
  unfold set32. exact (L.tier w a x m _ _ Checked).
Qed.

Lemma equal m : Reads m m.
Proof.
  apply intact. intros w _. split; [constructor|intro u;reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros;reflexivity.
  - intro u. split;reflexivity.
Qed.
End AguaLPendingWorkerGraphCode.
Print Assumptions AguaLPendingWorkerGraphCode.checked AguaLPendingWorkerGraphCode.roots
  AguaLPendingWorkerGraphCode.plain AguaLPendingWorkerGraphCode.tier.
