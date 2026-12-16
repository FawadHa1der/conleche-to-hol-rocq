(** The pin reader's ordinary code changes only unrelated arrays,
    high control cells and the derived expression columns 42 through 46.
    A finite source check accounts for every call and every store in the
    75 ordinary procedures. The three pool writers have separate proofs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLHoistFrame AguaLHoistEffects
  AguaLArenaWriteRecord AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLHoistFrame AguaLHoistEffects
  AguaLArenaWriteRecord AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinEffects.
Local Notation P := AguaCheckerSourceProgram.

Definition ordinary name := existsb (String.eqb name)
  (match String.length name with
   | 5%nat => ["der_b"]
   | 6%nat => ["mk_app";"mk_lam";"mk_let"]
   | 7%nat => ["ls_find";"mk_proj";"rom_u64"]
   | 8%nat => ["app_find";"lam_find";"limbs_eq";"lit_find";
       "lit_hash";"ls_match";"max_find";"memo_get";
       "rom_expr";"rom_name";"rset_put";"stk_push"]
   | 9%nat => ["bvar_find";"fvar_find";"imax_find";"intern_ls";
       "letE_find";"lit_match";"memo_push";"mk_forall";
       "nnum_find";"nstr_find";"proj_find";"rom_items";
       "rom_level";"rset_find";"sort_find";"succ_find";
       "zero_find"]
   | 10%nat => ["const_find";"erec_alloc";"intern_app";"intern_lam";
       "intern_lit";"intern_max";"nanon_find";"nstr_match";
       "param_find";"rom_ex_one";"rom_ex_ref";"rom_ex_two";
       "rom_levels";"rset_clear"]
   | 11%nat => ["forall_find";"intern_bvar";"intern_fvar";"intern_imax";
       "intern_letE";"intern_nnum";"intern_nstr";"intern_proj";
       "intern_sort";"intern_succ";"intern_zero";"rom_ex_leaf";
       "rom_lvls_go";"rom_pins_to";"rom_sets_to"]
   | 12%nat => ["intern_const";"intern_nanon";"intern_param";"rom_exprs_to";
       "rom_lists_to";"rom_tpins_to"]
   | 13%nat => ["intern_forall";"rom_tpairs_to"]
   | 15%nat => ["intern_all_pins";"intern_pin_sets"]
   | _ => [] end).

Definition pushes := [
   "app_push";"bvar_push";"const_push";"forall_push";
   "fvar_push";"imax_push";"lam_push";"letE_push";
   "lit_push";"ls_push";"max_push";"nanon_push";
   "nnum_push";"nstr_push";"param_push";"proj_push";
   "sort_push";"succ_push";"zero_push"].
Definition push name := existsb (String.eqb name) pushes.

Definition primitive c :=
  hoistSafeb (fun _ => false) c ||
  match c with
  | St32T a _ _ _ => (42 <=? a)%nat && (a <=? 46)%nat
  | _ => false
  end.

Definition persistent args :=
  match args with Const tier :: _ => X64Words.eqb tier (W 0) | _ => false end.
Definition action f args :=
  (push f && persistent args) || (ordinary f || (String.eqb f "rom_lit" ||
    ((String.eqb f "rom_put" || String.eqb f "stk_pool") && Nat.eqb (List.length args) 2))).

Definition scratch test :=
  match test with
  | Compare AguaL.Ne (Ld64 a (Const i)) (Const z) =>
      Nat.eqb a 1 && X64Words.eqb i (W 1) && X64Words.eqb z (W 0)
  | _ => false
  end.

Fixpoint safe c :=
  match c with
  | Seq a b => safe a && safe b
  | Ite test a b => (scratch test || safe a) && safe b
  | While _ a => safe a
  | Call _ f args => action f args
  | _ => primitive c
  end.
Definition check (p : program) :=
  forallb (fun e => negb (ordinary (fst e)) || safe (body (snd e))) p.

Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd, ordinary name = true -> lookup p name = Some fd ->
  safe (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Local Opaque AguaCheckerSourceProgram U W set64.

Lemma test_shape test :
  scratch test = true -> test = Compare AguaL.Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Proof.
  destruct test as [op x y|b c|b c|b]; intro Good; try discriminate Good.
  destruct op; try discriminate Good.
  destruct x as [w|j|op u v|a index|a index|a|a|test u v|table e|g|a t e|a t|src e|a t e|a t e hi];
    try discriminate Good.
  destruct index as [i| | | | | | | | | | | | | | ]; try discriminate Good.
  destruct y as [z| | | | | | | | | | | | | | ]; try discriminate Good.
  cbn [scratch] in Good. apply andb_true_iff in Good as [Both Z0].
  apply andb_true_iff in Both as [A I]. apply Nat.eqb_eq in A.
  apply X64Words.eqb_spec in I,Z0. subst. reflexivity.
Qed.

Lemma impossible x s test :
  Current x (heap s) -> evalC test s = Ok true -> scratch test = true -> False.
Proof.
  intros [_ (y & [NL _] & Off & _)] Test Kind.
  rewrite (test_shape _ Kind) in Test. cbn [evalC evalE bind] in Test.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [v|err] eqn:Read;
    cbn [bind evalCmp] in Test; [|discriminate].
  pose proof (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ NL))) as Flag.
  unfold Closed in Off. rewrite (front_id_ld64 _ _ _ _ Read),Off in Flag.
  rewrite Flag in Test. discriminate.
Qed.

Lemma first_argument args s values :
  persistent args = true -> evalArgs args s = Ok values ->
  exists tail, values = W 0 :: tail.
Proof.
  destruct args as [|e rest]; intros Check Args; [discriminate|].
  destruct e as [u| | | | | | | | | | | | | | ]; try discriminate Check.
  cbn [persistent] in Check. apply X64Words.eqb_spec in Check. subst u.
  cbn [evalArgs evalE bind] in Args.
  destruct (evalArgs rest s) as [tail|err]; [|discriminate].
  injection Args as Done. exists tail. exact (eq_sym Done).
Qed.

Lemma high x m t : HoistFrame m t -> Current x m -> Current x t.
Proof.
  intro F. refine (stable x m t _ _ _).
  - split; [intro c; exact (AguaLHoistFrame.store c _ _ F)|].
    split; [|split; [|split]].
    all: intro u; apply (hoist_frame_arrays _ _ F);
      [cbn [arr tierA]; lia|intro Same; apply (f_equal arr) in Same; discriminate].
  - unfold poolTop. apply (hoist_frame_low _ _ F).
    rewrite (U_W 0). change (0 mod wordModulus) with 0. lia.
  - unfold poolSavedTop,readWord. rewrite (hoist_frame_arrays _ _ F (tier0 62));
      [reflexivity|cbn [arr tier0];lia|discriminate].
Qed.

Lemma column x m a u i v :
  (42 <= a <= 46)%nat -> Current x m -> Current x (set32 m (tierA a u) i v).
Proof.
  intro Bounds.
  assert (Other : forall b, ((arr b < 42)%nat \/ (46 < arr b)%nat) ->
    words (set32 m (tierA a u) i v) b = words m b).
  { intros b Outside. unfold set32. apply words_set64_other.
    intro Same. subst b. cbn [arr tierA] in Outside. lia. }
  refine (stable x m (set32 m (tierA a u) i v) _ _ _).
  - split.
    + intro c. constructor.
      * unfold set32. apply size_set64.
      * unfold readWord. rewrite Other; [reflexivity|cbn [arr tier0];lia].
      * unfold readWord. rewrite Other; [reflexivity|cbn [arr tier0];lia].
      * intros t _. unfold count,readWord. rewrite Other; [reflexivity|cbn [arr tier0];lia].
      * intro t. split; apply Other; destruct c;
          cbn [arr tierA recordArray slotArray constructorSchema]; lia.
    + split; [|split; [|split]].
      all: intro t; apply Other; cbn [arr tierA];lia.
  - unfold set32,poolTop. apply read_word_set64_other.
    intro Same. apply (f_equal arr) in Same. cbn [arr tier0 tierA] in Same. lia.
  - unfold set32,poolSavedTop. apply read_word_set64_other.
    intro Same. apply (f_equal arr) in Same. cbn [arr tier0 tierA] in Same. lia.
Qed.

Lemma simple x k c s r t :
  primitive c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Safe Run Good. apply orb_true_iff in Safe as [Usual|Derived].
  - assert (NoCalls : HoistClosed (fun _ => false) P).
    { intros f fd Bad. discriminate. }
    exact (high _ _ _ (hoist_exec_frame _ _ NoCalls _ _ _ _ _ Usual Run) Good).
  - destruct c as [|x0 e|a j e|a j e|c d|b c d|b c|
      |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
      x0 source j e classes|a tier index value]; try discriminate Derived.
    apply andb_true_iff in Derived as [Low High]. apply Nat.leb_le in Low,High.
    rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [u [_ Rest]].
    destruct (bind_ok Rest) as [j [_ Last]].
    destruct (bind_ok Last) as [v [_ Write]].
    destruct (U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a u))));
      [|discriminate].
    injection Write as Signal Done. subst t.
    exact (column x _ a u j v (conj Low High) Good).
Qed.

End AguaLPendingPinEffects.
Print Assumptions AguaLPendingPinEffects.checked
  AguaLPendingPinEffects.closed
  AguaLPendingPinEffects.impossible
  AguaLPendingPinEffects.first_argument
  AguaLPendingPinEffects.high
  AguaLPendingPinEffects.column
  AguaLPendingPinEffects.simple.
