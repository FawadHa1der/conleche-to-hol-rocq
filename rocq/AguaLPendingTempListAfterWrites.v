(** Classify direct pool writes throughout check_a.  Only a full
    nonconstant word stored on the low tier inside a current persistent
    list slice can destroy an existing width proof. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLProtectedArray
  AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingTempListAfterCells AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLProtectedArray
  AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingTempListAfterCells.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterWrites.
Local Notation P := AguaCheckerSourceProgram.
Definition writers owner := existsb (String.eqb owner)
  ["div_add";"div_shl1";"div_sub";"iw_pool";"ls_put";"name_rec_i";
   "nat_add";"nat_dec";"nat_divmod";"nat_land";"nat_lor";"nat_mad";
   "nat_mul";"nat_shl";"nat_shr";"nat_sub";"nat_xor";"pool_copy0";
   "pre_ls_put";"pre_nat_dec";"promote_l_pool";"rom_lit";"spn_pool";
   "stk_pool";"str_ls1";"utf8_put"].
Definition constant e := match e with Const v => U v <? 4294967296 | _ => false end.
Definition writes owner c :=
  match c with
  | St64T 0 _ _ e => constant e || writers owner
  | Copy8W _ _ _ _ _ => true
  | _ => arraySafeb 0 (fun _ => false) c
  end.
Fixpoint accepted owner c :=
  match c with
  | Seq a b | Ite _ a b => accepted owner a && accepted owner b
  | While _ a => accepted owner a
  | Call _ f es => action owner f es
  | _ => simple c && writes owner c
  end.
Definition policy (p:program) := forallb
  (fun e => negb (ordinary (fst e)) || accepted (fst e) (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : policy p = true -> forall name fd,
  ordinary name = true -> lookup p name = Some fd ->
  accepted name (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Check name fd Yes Lookup;[discriminate|].
  cbn [policy forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb name key) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Lookup as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail _ _ Yes Lookup).
Qed.

Definition Stores fuel initial final := forall owner k tier j e s u x v i o n,
  writers owner = true -> constant e = false ->
  site fuel initial owner (Datatypes.S k) (St64T 0 tier j e) s ->
  evalE tier s = Ok u -> evalE j s = Ok x -> evalE e s = Ok v ->
  bound x (words (heap s) (tierA 0 u)) = true -> tierA 0 u = tier0 0 ->
  Pick (heap s) Ls i o n -> Pick final Ls i o n ->
  Inside o n -> Covers o n x -> Low v.

Local Opaque AguaCheckerSourceProgram U W set64.
Lemma literal s e v : constant e = true -> evalE e s = Ok v -> Low v.
Proof.
  destruct e; cbn [constant]; try discriminate.
  intros Size Value. cbn [evalE] in Value. injection Value as Eq. subst v.
  exact (proj1 (Z.ltb_lt _ _) Size).
Qed.
Lemma array final k c s r t :
  arraySafeb 0 (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept final (heap s) (heap t).
Proof.
  intros Clean Run. apply stable.
  exact (exec_array_preserved 0 (fun _ => false) P (Datatypes.S k)
    ltac:(intros fn fd Impossible;discriminate) c s r t Clean Run (tier0 0) eq_refl).
Qed.
Lemma copied final k dest di source si n s r t :
  step P (exec P k) (Copy8W dest di source si n) s = Ok (r,t) ->
  Kept final (heap s) (heap t).
Proof.
  intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [a [_ More]]. destruct (bind_ok More) as [x [_ Rest]].
  destruct (bind_ok Rest) as [y [_ Size]]. destruct (bind_ok Size) as [z [_ Done]].
  destruct (blockBound x z (words (heap s) a) && blockBound y z (src8 (heap s) source));
    [|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o len _ _ _ Fit0. exact (byte_copy a (src8 (heap s) source) o len
    (Z.to_nat (U z)) (heap s) x y Fit0).
Qed.

Section Path.
Variable fuel : nat.
Variable initial final : mem.
Hypothesis Store : Stores fuel initial final.
Lemma word_step owner k tier j e s r t :
  constant e || writers owner = true ->
  site fuel initial owner (Datatypes.S k) (St64T 0 tier j e) s ->
  step P (exec P k) (St64T 0 tier j e) s = Ok (r,t) ->
  Kept final (heap s) (heap t).
Proof.
  intros Safe Path0 Run. cbn [step] in Run.
  destruct (bind_ok Run) as [u [Tag More]]. destruct (bind_ok More) as [x [Index Rest]].
  destruct (bind_ok Rest) as [v [Value Done]].
  destruct (bound x (words (heap s) (tierA 0 u))) eqn:Slot;[|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o n Was End Size Before. refine (store (heap s) (tierA 0 u) x v o n _ Before).
  intros Array Hit. destruct (constant e) eqn:Known.
  - exact (literal _ _ _ Known Value).
  - try rewrite Known in Safe. cbn [orb] in Safe.
    exact (Store _ _ _ _ _ _ _ _ _ _ _ _ Safe Known Path0 Tag Index Value Slot
      Array Was End Size Hit).
Qed.

Lemma primary owner k c s r t :
  writes owner c = true ->
  site fuel initial owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept final (heap s) (heap t).
Proof.
  destruct c as
    [|x e|a j e|a j e|a b|test a b|test a|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros Safe Path0 Run;try match type of Run with
    | step _ _ ?code _ = _ => exact (array final k code s r t Safe Run)
    end.
  - destruct a as [|a].
    + exact (word_step _ _ _ _ _ _ _ _ Safe Path0 Run).
    + exact (array final k _ _ _ _ Safe Run).
  - exact (copied final k _ _ _ _ _ _ _ _ Run).
Qed.

Lemma primitive k owner c s r t :
  simple c && writes owner c = true ->
  site fuel initial owner (Datatypes.S k) c s ->
  exec P (Datatypes.S k) c s = Ok (r,t) ->
  Valid final (heap s) -> Valid final (heap t).
Proof.
  intros Safe Path0 Run Live. apply andb_true_iff in Safe as [Clean Allowed].
  rewrite exec_unroll in Run.
  exact (transfer _ _ _ (standard _ _ _ _ _ Clean Run)
    (change_pool _ _ _ (primary _ _ _ _ _ _ Allowed Path0 Run) Live)).
Qed.
End Path.
End AguaLPendingTempListAfterWrites.
Print Assumptions AguaLPendingTempListAfterWrites.checked
  AguaLPendingTempListAfterWrites.primitive.
