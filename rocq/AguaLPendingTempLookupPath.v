(** The slp_go replacement vector comes from the real ls_node result
    in rec_fire_levels and remains unchanged through recursive slp_go
    steps, including both successful interner arms. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLPendingLqPath AguaLPendingParamSlpSites
  AguaLPendingPinReadLevel AguaLPendingPinLevelPath AguaLPendingTempLookup
  AguaLPendingTempSites AguaLPendingTempListRead
  AguaCheckerSourcePart043 AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempLookupPath.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module L := AguaLPendingTempListRead.
Module V := AguaLPendingTempLookup.
Module S := AguaLPendingTempSites.
Module C := AguaLPendingParamSlpSites.
Module K := AguaLPendingPinLevelPath.
Definition allowed f := existsb (String.eqb f)
  ["keys_push";"ek_copy";"lp_lookup";"lv_intern";"lv_node";
   "intern_zero";"intern_param";"intern_succ";"intern_max";"intern_imax";
   "zero_find";"param_find";"succ_find";"max_find";"imax_find";
   "zero_push";"param_push";"succ_push";"max_push";"imax_push"].
Lemma pool : ArrayClosed 0 allowed P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Definition special o := String.eqb o "rec_fire_levels" || String.eqb o "slp_go".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "slp_go")
  | _ => true
  end.
Definition policy (p:program) := forallb
  (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> quiet (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub run exec invoke X64Words.eqb.
Definition Vector s := V.Span (heap s) (locals s 5) (locals s 6).
Lemma move k f xs s vs t p n :
  allowed f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  V.Span (heap s) p n -> V.Span (heap t) p n.
Proof.
  intros Good Run Before j x Inside Load. unfold V.cell,ld64 in Load.
  rewrite (call_array_preserved 0 allowed P k f xs s vs t pool Good Run (tierA 0 _) eq_refl) in Load.
  exact (Before j x Inside Load).
Qed.
Lemma keep k xs f es s t :
  allowed f = true -> Nat.eqb xs 5 = false -> Nat.eqb xs 6 = false ->
  Vector s -> step P (exec P k) (Call [xs] f es) s = Ok (Normal,t) -> Vector t.
Proof.
  intros Good A B Before Run. destruct (D.called _ _ _ _ _ _ Run)
    as (args & vs & u & _ & Call & Last). subst t.
  change (V.Span (heap u) (if Nat.eqb 5 xs then hd (W 0) vs else locals u 5)
    (if Nat.eqb 6 xs then hd (W 0) vs else locals u 6)).
  rewrite (Nat.eqb_sym 5 xs),A,(Nat.eqb_sym 6 xs),B,(@invoke_locals _ _ _ _ _ _ _ Call).
  exact (move k f _ _ _ _ _ _ Good Call Before).
Qed.
Lemma branch k test f g es fs s t :
  allowed f = true -> allowed g = true -> Vector s ->
  step P (exec P k) (Ite test (Call [9%nat] f es) (Call [9%nat] g fs)) s = Ok (Normal,t) ->
  Vector t.
Proof.
  intros A B Before Run. cbn [step] in Run. destruct (bind_ok Run) as [[|] [_ Selected]].
  - exact (keep k 9 f es s t A eq_refl eq_refl Before Selected).
  - exact (keep k 9 g fs s t B eq_refl eq_refl Before Selected).
Qed.
Lemma stored k i e s t : Vector s ->
  step P (exec P k) (St64 144 i e) s = Ok (Normal,t) -> Vector t.
Proof.
  intros Before Run. cbn [step] in Run.
  destruct (bind_ok Run) as [j [_ More]]. destruct (bind_ok More) as [v [_ Last]].
  destruct (bound j (words (heap s) (tier0 144)));[|discriminate].
  injection Last as Eq. subst t. exact Before.
Qed.
Definition Input f s := f = "slp_go" -> Vector s.
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es =>
      (f = "slp_go" -> forall vs, evalArgs es s = Ok vs ->
        Vector (State (heap s) (localsInit vs))) /\
      (owner = "slp_go" -> f = "lp_lookup" -> Vector s)
  | _ => True
  end.
Lemma plain owner k c s : owner <> "slp_go" -> quiet c = true -> Scope owner k c s.
Proof.
  intro Other. revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - intros j u. exact (IHa _ _ Safe).
  - split;[intro Eq;subst f;discriminate|intro Eq;contradiction].
Qed.
Lemma stop o k test e b s :
  Scope o k b s -> Scope o k (Seq (Ite test (Stop e) Skip) b) s.
Proof.
  intro Next. split;[exact (conj I I)|]. intros t Run.
  pose proof (K.bypass _ _ _ _ _ Run eq_refl) as Eq. now subst t.
Qed.
Lemma levels k s : L.Lists (heap s) ->
  Scope "rec_fire_levels" k (body AguaCheckerSourceFn1397) s.
Proof.
  intro Lists. cbn [body AguaCheckerSourceFn1397].
  split;[apply plain;[discriminate|reflexivity]|]. intros u First.
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & a & Eval & Call & Last).
  change (Ok [locals s 5] = Ok xs) in Eval. injection Eval as Eq. subst xs u.
  destruct (L.read _ _ _ _ _ Lists Call) as [Same Span]. subst a.
  split;[apply plain;[discriminate|reflexivity]|]. intros v Second.
  destruct (D.called _ _ _ _ _ _ Second) as (ys & ws & b & _ & Keys & End).
  pose proof (move k "keys_push" _ _ _ _ (hd (W 0) vs) (hd (W 0) (tl vs))
    eq_refl Keys Span) as Keep.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Keys) as Loc. subst v.
  split;[exact I|]. intros w Assign0. cbn [step] in Assign0.
  destruct (bind_ok Assign0) as [z [_ Done]]. injection Done as Eq. subst w.
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[apply plain;[discriminate|reflexivity]|]. apply stop. apply stop.
  split;[|intros;apply plain;[discriminate|reflexivity]].
  split;[|discriminate]. intros _ args Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args.
  change (V.Span (heap b) (locals b 8) (locals b 9)). rewrite Loc. exact Keep.
Qed.
Lemma recursive k s : Vector s -> Scope "slp_go" k (body AguaCheckerSourceFn1523) s.
Proof.
  intro Input0. cbn [body AguaCheckerSourceFn1523].
  split;[exact (conj I I)|]. intros u Guard.
  pose proof (K.bypass _ _ _ _ _ Guard eq_refl) as Back. subst u.
  split;[split;[discriminate|intros;exact Input0]|]. intros v Lookup.
  destruct (D.called _ _ _ _ _ _ Lookup) as (xs & vs & a & _ & Call & Last).
  pose proof (move k "lp_lookup" xs s vs a _ _ eq_refl Call Input0) as Keep.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Loc. subst v.
  assert (Next : Vector (setLocs a [7%nat;8%nat] vs)).
  { change (V.Span (heap a) (locals a 5) (locals a 6)). rewrite Loc. exact Keep. }
  split;[split;split;[discriminate|intros _;discriminate|discriminate|intros _;discriminate]|].
  intros w Choose.
  pose proof (branch k _ "lv_intern" "intern_param" _ _ _ _ eq_refl eq_refl Next Choose) as Stable.
  apply stop. split;[exact I|]. intros last Store.
  pose proof (stored _ _ _ _ _ Stable Store) as Final.
  split;[|intros;exact I]. split;[|intros _;discriminate].
  intros _ args Args. cbn [evalArgs evalE bind] in Args.
  injection Args as Eq. subst args. exact Final.
Qed.
Definition At owner n c s := match n with
  | O => True | Datatypes.S k => Scope owner k c s
  end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Definition Rows := forall k s,
  site "rec_fire_levels" (Datatypes.S k) (body AguaCheckerSourceFn1397) s -> L.Lists (heap s).
Hypothesis Start : root <> "slp_go".
Hypothesis Reads : Rows.
Lemma enter f n fd s :
  lookup P f = Some fd -> site f n (body fd) s -> Input f s -> At f n (body fd) s.
Proof.
  intros Find Path Arg. destruct n as [|k];[exact I|].
  destruct (special f) eqn:Check.
  2:{ apply plain;[intro Eq;subst f;discriminate Check|exact (closed _ checked _ _ Find Check)]. }
  unfold special in Check. apply orb_true_iff in Check as [Fire|Slp].
  - apply String.eqb_eq in Fire. subst f. rewrite C.levels_code in Find. injection Find as Eq. subst fd.
    exact (levels _ _ (Reads _ _ Path)).
  - apply String.eqb_eq in Slp. subst f. rewrite C.slp_code in Find. injection Find as Eq. subst fd.
    exact (recursive _ _ (Arg eq_refl)).
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Lookup (@Begin _ _ _ _ _ Lookup)
      (fun Eq => False_rect _ (Start Eq))).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - refine (enter _ _ _ _ Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) _).
    intro Eq. exact (proj1 IH Eq _ Args).
Qed.
Theorem lookup_inputs : S.LookupInputs root fuel actual initial.
Proof.
  intros k s Path. exact (proj2 (path _ _ _ _ Path) eq_refl eq_refl).
Qed.
End Root.
End AguaLPendingTempLookupPath.
Print Assumptions AguaLPendingTempLookupPath.lookup_inputs.
