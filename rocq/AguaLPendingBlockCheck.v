(** A reflected checker for the inductive-declaration call graph.
    A region is a local containing the base returned by erec_alloc,
    paired with its statically known width. A statement that can write
    the base local invalidates the region. No region is assumed at loop
    heads or on entry to a function. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLBce AguaLBceFacts AguaLBceLoads AguaLBcePostContract AguaLBcePost
  AguaLEnvPromoteKeep AguaLPendingDeclSafe AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBcePostContract AguaLBcePost AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockCheck.

Definition driver name := existsb (String.eqb name)
  ["basis_pin_hit";"block_caps_at";"block_caps_fin";"check_basis_decl";
   "check_block";"check_block_inds";"check_block_pass";"check_block_rec";
   "check_block_tables";"check_block_tables_one";"check_block_tail";"check_block_tail_rec";
   "check_block_tele";"check_block_teles";"check_ind_decl";"check_struct_proj_table";
   "check_sum_tele";"check_sum_tele_slow";"class_fe_r";"class_fe_r_go";
   "class_fe_r_rec";"class_rec_ty_ok";"class_rec_tys_ok";"cons_block_ctors";
   "cons_block_inds";"cons_block_recs_push";"cons_block_recs_tf";"cons_sum_ctors";
   "ctor_info_rec";"cv_new";"gen_rec_check";"gen_rec_check_prep";
   "ind_info_rec";"rci_block";"rci_block_to";"rec_info_rec";
   "rom_basis_decls";"rom_basis_decls_a";"rom_ci";"sum_rules";
   "sum_rules_go";"tgt_rule_nested";"tgt_stored_rules";"tgt_stored_rules_remap"].

Definition leaf name n :=
  (String.eqb name "rci_ci" && Nat.eqb n 1) ||
  ((String.eqb name "block_caps_at_er_copy" && Nat.eqb n 2) ||
  ((String.eqb name "er_from_iw" && Nat.eqb n 2) ||
  ((String.eqb name "lv_zero_caps" && Nat.eqb n 1) ||
  ((String.eqb name "rules_to_erec" && Nat.eqb n 2) ||
   (String.eqb name "erec_alloc" && Nat.eqb n 1))))).
Definition supported name n :=
  AguaLPendingDeclSafe.stable name || (driver name || leaf name n).

Definition region := option (nat * Z).
Definition valid old (r : region) s :=
  match r with None => True | Some (x,n) => Room old (locals s x) n end.
Definition allocated c :=
  match c with
  | Call [x] name [Const n] =>
      if String.eqb name "erec_alloc" then Some (x,n) else None
  | _ => None
  end.
Definition after (r : region) c : region :=
  match allocated c with
  | Some (x,n) => Some (x,U n)
  | None =>
      match r with
      | Some (x,_) => if existsb (Nat.eqb x) (AguaLBce.writes c) then None else r
      | None => None
      end
  end.

Definition covered (r : region) e width :=
  match r with
  | Some (x,n) =>
      match e with
      | Var y => Nat.eqb x y && (width <=? n)
      | Binary BAdd (Var y) (Const k) => Nat.eqb x y && (U k + width <=? n)
      | _ => false
      end
  | None => false
  end.

Definition put r name es :=
  match es with
  | e::rest => String.eqb name "er_put5" && (Nat.eqb (List.length rest) 5 && covered r e 5)
  | _ => false
  end.

Fixpoint fits r c :=
  match c with
  | Skip | Assign _ _ | Return _ | Break | Stop _ => true
  | St64 a e _ => Nat.eqb a 200 || (Nat.eqb a 136 && covered r e 1)
  | Seq x y => fits r x && fits (after r x) y
  | Ite _ x y => fits r x && fits r y
  | While _ body => fits None body
  | Call _ name args => supported name (List.length args) || put r name args
  | _ => false
  end.

Definition check (p : program) :=
  forallb (fun entry => negb (driver (fst entry)) || fits None (body (snd entry))) p.
Lemma driver_safe : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma checked p :
  check p = true -> forall name fd, driver name = true ->
    lookup p name = Some fd -> fits None (body fd) = true.
Proof.
  induction p as [|[key entry] rest IH]; intros Program name fd Allowed Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb name key) eqn:Equal.
  - apply String.eqb_eq in Equal. subst name. injection Lookup as Same. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail name fd Allowed Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram U W add X64Words.eqb invoke.
Lemma address old r e width s v :
  valid old r s -> 0 <= width -> covered r e width = true ->
  evalE e s = Ok v -> Room old v width.
Proof.
  destruct r as [[slot n]|]; [|discriminate].
  cbn [valid]. intros Space Nonnegative.
  destruct e as [constant|x|op l r|a i|a i|a|a|c l r|data i|g|
    a tier i|a tier|source i|a tier i|a tier i high];
    cbn [covered]; try discriminate.
  - intros Safe Run. apply andb_true_iff in Safe as [X Size].
    apply Nat.eqb_eq in X. apply Z.leb_le in Size. subst x.
    cbn [evalE] in Run. injection Run as Same. subst v.
    unfold Room in *. lia.
  - destruct op; try discriminate. destruct l; try discriminate. destruct r; try discriminate.
    intros Safe Run. apply andb_true_iff in Safe as [X Size].
    apply Nat.eqb_eq in X. apply Z.leb_le in Size. subst.
    cbn [evalE evalBin bind] in Run. injection Run as Eq. subst v.
    match goal with
    | |- Room _ (add _ ?offset) _ =>
        rewrite <- (W_U offset);
        exact (AguaLEnvPromoteKeep.offset old _ n _ width Space
          (proj1 (U_range offset)) Nonnegative Size)
    end.
Qed.

Lemma allocation c x n :
  allocated c = Some (x,n) -> c = Call [x] "erec_alloc" [Const n].
Proof.
  destruct c as [| | | | | | | | |xs name es| | | | | | | ]; try discriminate.
  destruct xs as [|slot [|extra tail]]; try discriminate.
  destruct es as [|e es]; [discriminate|].
  destruct e; try discriminate.
  destruct es as [|extra tail]; [|discriminate].
  cbn [allocated]. destruct (String.eqb name "erec_alloc") eqn:Name; [|discriminate].
  apply String.eqb_eq in Name. subst name. intro Same. injection Same as X N.
  subst. reflexivity.
Qed.

Lemma next old k r c s sig t :
  Keep old (heap s) -> valid old r s ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
  valid old (after r c) t.
Proof.
  intros Kept Valid Run. unfold after.
  destruct (allocated c) as [[x n]|] eqn:A.
  - apply allocation in A. subst c.
    cbn [step evalArgs evalE bind] in Run.
    destruct (bind_ok Run) as [[values mid] [Call Result]].
    injection Result as Signal Final. subst t.
    cbn [valid setLocs setLoc locals]. rewrite Nat.eqb_refl.
    exact (proj2 (alloc old k n s values mid Kept Call)).
  - destruct r as [[x n]|]; [|exact I].
    destruct (existsb (Nat.eqb x) (AguaLBce.writes c)) eqn:Changed; [exact I|].
    assert (Safe : ~ In x (AguaLBce.writes c)).
    { intro Member.
      assert (Hit : existsb (Nat.eqb x) (AguaLBce.writes c) = true).
      { apply existsb_exists. exists x. exact (conj Member (Nat.eqb_refl x)). }
      rewrite Hit in Changed. discriminate. }
    pose proof (@fsound_stepExec AguaCheckerSourceProgram k c s AguaLBce.empty
      sig t Run (AguaLBceFacts.holds_empty s)) as Post.
    cbn [valid]. rewrite (post_locals Post x Safe). exact Valid.
Qed.
End AguaLPendingBlockCheck.
Print Assumptions AguaLPendingBlockCheck.driver_safe.
Print Assumptions AguaLPendingBlockCheck.next.
