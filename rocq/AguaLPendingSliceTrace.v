(** Follow all phase-A branches and recursive calls. Only the four
    interners may invoke a slice writer, and the finite caller sets are
    checked against the full generated checker. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchema AguaLPendingLqPath AguaLInlineBody
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchema AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceTrace.
Local Notation P := AguaCheckerSourceProgram.
Definition ordinary name := negb (existsb (String.eqb name)
  ["check";"check_b";"intern_lit";"intern_lit_str";"intern_ls";"intern_nstr";
   "lit_push";"lit_push_str";"ls_push";"nstr_push"]).
Definition allowed owner name :=
  existsb (String.eqb owner)
    (if String.eqb name "intern_lit" then
       ["nat_add_lit";"nat_div_lit";"nat_gcd_lit";"nat_land_lit";"nat_lor_lit";
        "nat_mod_lit";"nat_mul_lit";"nat_pow_lit";"nat_pred_lit";"nat_shl_lit";
        "nat_shr_lit";"nat_sub_lit";"nat_xor_lit";"node_lit";"pi_lit";"pre_node_lit";"rom_lit"]
     else if String.eqb name "intern_lit_str" then ["node_lit_str";"pi_lit_str";"pre_node_lit_str"]
     else if String.eqb name "intern_ls" then
       ["intern_ls_iw";"intern_reserved_pins";"node_const";"pi_ls";"pre_node_const";
        "rom_levels";"spn_ls";"str_ls1"]
     else ["apply_nstr";"name_rec";"name_rec_i";"pi_nstr";"rom_name"]).
Definition action owner f (args : list expr) :=
  ordinary f ||
   (allowed owner f &&
    (((String.eqb f "intern_lit" || String.eqb f "intern_lit_str" || String.eqb f "intern_ls") &&
       Nat.eqb (List.length args) 2) ||
     (String.eqb f "intern_nstr" && Nat.eqb (List.length args) 3))).
Fixpoint safe owner c :=
  match c with
  | Seq a b | Ite _ a b => safe owner a && safe owner b
  | While _ a => safe owner a
  | Call _ f args => action owner f args
  | _ => simple c
  end.
Definition check (p : program) :=
  forallb (fun e => negb (ordinary (fst e)) || safe (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p :
  check p = true -> forall name fd, ordinary name = true -> lookup p name = Some fd ->
  safe name (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Inductive Place : Form -> string -> string -> list word -> Prop :=
| Literal : Place Lit "intern_lit" "lit_push" []
| StringLit : Place Lit "intern_lit_str" "lit_push_str" []
| Levels : Place Ls "intern_ls" "ls_push" []
| Name parent : Place Nstr "intern_nstr" "nstr_push" [parent].
Definition site fuel initial := Reach "check_a" fuel [W 0] initial.
Definition Origin fuel initial f i o n :=
  exists owner k outputs name args s replies t writer prefix,
    Place f name writer prefix /\ allowed owner name = true /\
    site fuel initial owner (Datatypes.S k) (Call outputs name args) s /\
    evalArgs args s = Ok (List.app prefix [o;n]) /\
    invoke P (exec P k) name (List.app prefix [o;n]) s = Ok (replies,t) /\
    Inserted k f (heap s) writer prefix i o n.
Local Opaque AguaCheckerSourceProgram.
Section Prefix.
Variable fuel : nat.
Variable initial : mem.
Local Notation Valid := (Good (Origin fuel initial)).
Definition Sound n :=
  forall c owner s r t,
    safe owner c = true ->
    site fuel initial owner n c s ->
    Valid (heap s) ->
    exec P n c s = Ok (r,t) ->
    Valid (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary f = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros IH Selected Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (closed _ checked f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Lemma dispatch k owner outputs f args s values replies t :
  Sound k -> action owner f args = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros IH Safe Path Args Run Live.
  unfold action in Safe. apply orb_true_iff in Safe as [Ordinary|Special].
  { exact (descend _ _ _ _ _ _ _ _ _ IH Ordinary Path Args Run Live). }
  apply andb_true_iff in Special as [Allowed Kind].
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Kind.
  apply orb_true_iff in Kind as [Pairs|Names].
  - apply andb_true_iff in Pairs as [Kind Size].
    destruct values as [|o [|n [|extra rest]]]; try discriminate Size.
    apply orb_true_iff in Kind as [Lits|Lists].
    + apply orb_true_iff in Lits as [Plain|Str].
      * apply String.eqb_eq in Plain. subst f.
        refine (AguaLPendingSliceIntern.pair (Origin fuel initial) Lit _ _ _ _ _ k o n s replies t internL eq_refl writerL Run _ Live).
        intros i New. exists owner,k,outputs,"intern_lit",args,s,replies,t,"lit_push",[].
        exact (conj Literal (conj Allowed (conj Path (conj Args (conj Run New))))).
      * apply String.eqb_eq in Str. subst f.
        refine (AguaLPendingSliceIntern.pair (Origin fuel initial) Lit _ _ _ _ _ k o n s replies t internS eq_refl writerS Run _ Live).
        intros i New. exists owner,k,outputs,"intern_lit_str",args,s,replies,t,"lit_push_str",[].
        exact (conj StringLit (conj Allowed (conj Path (conj Args (conj Run New))))).
    + apply String.eqb_eq in Lists. subst f.
      refine (AguaLPendingSliceIntern.pair (Origin fuel initial) Ls _ _ _ _ _ k o n s replies t internU eq_refl writerU Run _ Live).
      intros i New. exists owner,k,outputs,"intern_ls",args,s,replies,t,"ls_push",[].
      exact (conj Levels (conj Allowed (conj Path (conj Args (conj Run New))))).
  - apply andb_true_iff in Names as [Kind Size].
    destruct values as [|parent [|o [|n [|extra rest]]]]; try discriminate Size.
    apply String.eqb_eq in Kind. subst f.
    refine (AguaLPendingSliceIntern.named (Origin fuel initial) k parent o n s replies t Run _ Live).
    intros i New. exists owner,k,outputs,"intern_nstr",args,s,replies,t,"nstr_push",[parent].
    exact (conj (Name parent) (conj Allowed (conj Path (conj Args (conj Run New))))).
Qed.
Lemma primitive k c s r t :
  simple c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros Safe Run Live.
  exact (transfer _ (heap s) (heap t) (standard k c s r t Safe Run) Live).
Qed.
Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (primitive k code s r t Safe Run Good)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Valid (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Valid (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (dispatch _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Safe Path Args Call Good).
Qed.

Lemma sound : forall k, Sound k.
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j IH).
Qed.
End Prefix.

Theorem check_a fuel first vs t :
  Good (Origin fuel (heap first)) (heap first) ->
  invoke P (exec P fuel) "check_a" [W 0] first = Ok (vs,t) ->
  Good (Origin fuel (heap first)) (heap t).
Proof.
  intros Initial Run. unfold invoke in Run.
  destruct (lookup P "check_a") as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst t.
  exact (sound fuel (heap first) fuel (body fd) "check_a" _ _ _
    (closed _ checked "check_a" fd eq_refl Lookup)
    (@Begin "check_a" fuel [W 0] (heap first) fd Lookup)
    Initial Body).
Qed.
End AguaLPendingSliceTrace.
Print Assumptions AguaLPendingSliceTrace.checked AguaLPendingSliceTrace.dispatch
  AguaLPendingSliceTrace.check_a.
