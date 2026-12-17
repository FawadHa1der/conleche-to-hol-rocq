(** The source environment and pool arrays survive every lv_sub_int
    call. Both slice walkers advance by one while retaining the
    replacement vector. Their first entries use ls_node's actual
    two-word result in rec_fire_levels and sls_memo. Adapted from
    AguaLPendingTempLookup, TempLookupPath, and TempSubPath. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLReadOnlyCalls AguaLPendingLqPath AguaLPendingParamSlpSites
  AguaLPendingPinReadLevel AguaLPendingParamVectors AguaLPendingTempLookup
  AguaLPendingTempListRead AguaLPendingTempLookupPath AguaLPendingTempRoute
  AguaLPendingTempSubPath AguaCheckerSourcePart043 AguaCheckerSourcePart047
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLReadOnlyCalls AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSliceCalls.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module L := AguaLPendingTempListRead.
Module V := AguaLPendingTempLookup.
Module Q := AguaLPendingTempLookupPath.
Module R := AguaLPendingTempSubPath.
Module C := AguaLPendingParamSlpSites.
Module H := AguaLPendingTempRoute.

Definition allowed f := Q.allowed f || existsb (String.eqb f)
  ["lv_sub_int";"lp_substl";"lh_mk"].
Lemma pool : ArrayClosed 0 allowed P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma env : ArrayClosed 136 allowed P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma search : ReadOnlyClosed (String.eqb "ilpls_find") P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.
Lemma sls_memo_code : lookup P "sls_memo" = Some AguaCheckerSourceFn1525.
Proof. reflexivity. Qed.
Definition special o := (String.eqb o "rec_fire_levels" || String.eqb o "sls_memo") ||
  (String.eqb o "sle_go" || String.eqb o "sls_go").
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "sle_go" || String.eqb f "sls_go")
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
Lemma tail m base count :
  R.Env m base count -> count <> W 0 -> R.Env m (add base (W 1)) (sub count (W 1)).
Proof.
  intros Vector Nonzero j n Index Load.
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite AguaLPendingParamVectors.zero. }
  rewrite sub_unsigned,AguaLPendingParamVectors.one,Z.mod_small in Index by lia.
  apply (Vector (1+j) n);[lia|].
  rewrite add_assoc in Load. assert (add (W 1) (W j) = W (1+j)) as Inc.
  { apply U_injective. rewrite add_unsigned,AguaLPendingParamVectors.one,!U_W,(Z.mod_small j wordModulus) by lia. reflexivity. }
  now rewrite Inc in Load.
Qed.
Lemma move k f xs s vs t p n :
  allowed f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  V.Span (heap s) p n -> V.Span (heap t) p n.
Proof.
  intros Good Run Before j x Inside Load. unfold V.cell,ld64 in Load.
  rewrite (call_array_preserved 0 allowed P k f xs s vs t pool Good Run (tierA 0 _) eq_refl) in Load.
  exact (Before j x Inside Load).
Qed.
Lemma move_env k f xs s vs t p n :
  allowed f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  R.Env (heap s) p n -> R.Env (heap t) p n.
Proof.
  intros Good Run Before j x Inside Load. unfold ld64 in Load.
  rewrite (call_array_preserved 136 allowed P k f xs s vs t env Good Run (tier0 136) eq_refl) in Load.
  exact (Before j x Inside Load).
Qed.

Definition Input f s :=
  (f = "sle_go" -> locals s 1 <> W 0 ->
    R.Env (heap s) (locals s 0) (locals s 1) /\ R.Vector s) /\
  (f = "sls_go" -> locals s 1 <> W 0 ->
    V.Span (heap s) (locals s 0) (locals s 1) /\ R.Vector s).
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope k b t
  | Ite test a b => forall flag, evalC test s = Ok flag ->
      if flag then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Input f (State (heap s) (localsInit vs))
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B].
    intros [|] _;[exact (IHa k s A)|exact (IHb k s B)].
  - intros j u. exact (IHa _ _ Safe).
  - intros vs _;split;intro Eq;subst f;discriminate Safe.
Qed.
Lemma stop k test e b s :
  Scope k b s -> Scope k (Seq (Ite test (Stop e) Skip) b) s.
Proof.
  intro Next. split;[intros [|] _;exact I|]. intros t Run.
  destruct (H.skipped _ _ _ _ _ Run eq_refl) as [_ Eq]. now subst t.
Qed.

Definition Environment s := locals s 0 <> W 0 -> locals s 2 <> W 0 ->
  R.Env (heap s) (locals s 1) (locals s 2).
Lemma levels k s : L.Lists (heap s) -> Environment s ->
  Scope k (body AguaCheckerSourceFn1397) s.
Proof.
  intros Lists Source. cbn [body AguaCheckerSourceFn1397].
  split;[apply plain;reflexivity|]. intros u First.
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & a & Eval & Call & Last).
  change (Ok [locals s 5] = Ok xs) in Eval. injection Eval as Eq. subst xs u.
  destruct (L.read _ _ _ _ _ Lists Call) as [Same Span]. subst a.
  split;[apply plain;reflexivity|]. intros v Second.
  destruct (D.called _ _ _ _ _ _ Second) as (ys & ws & b & _ & Keys & End).
  pose proof (move k "keys_push" _ _ _ _ (hd (W 0) vs) (hd (W 0) (tl vs))
    eq_refl Keys Span) as Keep.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Keys) as Loc. subst v.
  split;[exact I|]. intros w Assign0. cbn [step] in Assign0.
  destruct (bind_ok Assign0) as [z [_ Done]]. injection Done as Eq. subst w.
  split;[|intros;apply plain;reflexivity].
  intros [|] Chosen;[|apply plain;reflexivity].
  change (Ok (negb (X64Words.eqb (locals b 0) (W 0))) = Ok true) in Chosen.
  injection Chosen as Ch. rewrite Loc in Ch. apply negb_true_iff in Ch.
  apply X64Words.eqb_false in Ch.
  apply stop. apply stop. split;[|intros;apply plain;reflexivity].
  intros args Args. cbn [evalArgs evalE bind] in Args. injection Args as Arg. subst args.
  split;[intros _|discriminate].
  change (locals b 2 <> W 0 ->
    R.Env (heap b) (locals b 1) (locals b 2) /\ V.Span (heap b) (locals b 8) (locals b 9)).
  rewrite Loc. intros Nonempty. split;[|exact Keep].
  exact (move_env k "keys_push" _ _ _ _ _ _ eq_refl Keys (Source Ch Nonempty)).
Qed.
Lemma memo k s : L.Lists (heap s) -> R.Replacement s ->
  Scope k (body AguaCheckerSourceFn1525) s.
Proof.
  intros Lists Vector. cbn [body AguaCheckerSourceFn1525].
  split;[apply plain;reflexivity|]. intros u First.
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & a & _ & Call & Last).
  pose proof (read_only_call _ P k "ilpls_find" _ _ _ _ search eq_refl Call) as Back.
  subst a u. split;[intros [|] _;exact I|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [_ Same]. subst t.
  split;[apply plain;reflexivity|]. intros v Second.
  destruct (D.called _ _ _ _ _ _ Second) as (ys & ws & b & Eval & Read & End).
  change (Ok [locals s 0] = Ok ys) in Eval. injection Eval as Eq. subst ys v.
  destruct (L.read k (setLocs s [5%nat;6%nat;7%nat] vs) (locals s 0) ws b
    Lists Read) as [Same Span]. subst b.
  split;[exact I|]. intros w Assign0. cbn [step] in Assign0.
  destruct (bind_ok Assign0) as [z [_ Done]]. injection Done as Eq. subst w.
  apply stop. apply stop. split;[|intros;apply plain;reflexivity].
  intros args Args. cbn [evalArgs evalE bind] in Args. injection Args as Arg. subst args.
  split;[discriminate|intros _ _]. exact (conj Span Vector).
Qed.

Lemma recursive_env k s :
  Input "sle_go" s -> Scope k (body AguaCheckerSourceFn1520) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1520].
  split;[intros [|] _;exact I|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [Test Back]. subst t.
  change (Ok (X64Words.eqb (locals s 1) (W 0)) = Ok false) in Test.
  injection Test as N. pose proof (proj1 (X64Words.eqb_false _ _) N) as Nonempty.
  destruct (proj1 Before eq_refl Nonempty) as [Span Vector].
  split;[apply plain;reflexivity|]. intros u Sub.
  destruct (D.called _ _ _ _ _ _ Sub) as (xs & vs & a & _ & Call & End). subst u.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Loc.
  pose proof (move_env k "lv_sub_int" _ _ _ _ _ _ eq_refl Call
    (tail _ _ _ Span Nonempty)) as Rest.
  pose proof (move k "lv_sub_int" _ _ _ _ _ _ eq_refl Call Vector) as Keep.
  apply stop. split;[exact I|]. intros w Store.
  cbn [step evalE bind] in Store.
  cbn [setLocs setLoc heap locals Nat.eqb] in Store.
  destruct (bound (locals a 2) (words (heap a) (tier0 144)));[|discriminate Store].
  injection Store as Eq. subst w.
  split;[|intros;exact I]. intros args Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Selected. subst args.
  split;[intros _ _|discriminate].
  change (R.Env (heap a) (add (locals a 0) (W 1)) (sub (locals a 1) (W 1)) /\
          V.Span (heap a) (locals a 5) (locals a 6)).
  rewrite Loc. exact (conj Rest Keep).
Qed.

Lemma recursive_list k s :
  Input "sls_go" s -> Scope k (body AguaCheckerSourceFn1524) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1524].
  split;[intros [|] _;exact I|]. intros t Guard.
  destruct (H.skipped _ _ _ _ _ Guard eq_refl) as [Test Back]. subst t.
  change (Ok (X64Words.eqb (locals s 1) (W 0)) = Ok false) in Test.
  injection Test as N. pose proof (proj1 (X64Words.eqb_false _ _) N) as Nonempty.
  destruct (proj2 Before eq_refl Nonempty) as [Span Vector].
  split;[apply plain;reflexivity|]. intros u Sub.
  destruct (D.called _ _ _ _ _ _ Sub) as (xs & vs & a & _ & Call & End). subst u.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Loc.
  pose proof (move k "lv_sub_int" _ _ _ _ _ _ eq_refl Call
    (V.tail _ _ _ Span Nonempty)) as Rest.
  pose proof (move k "lv_sub_int" _ _ _ _ _ _ eq_refl Call Vector) as Keep.
  apply stop. split;[exact I|]. intros w Store.
  cbn [step evalE bind] in Store.
  cbn [setLocs setLoc heap locals Nat.eqb] in Store.
  destruct (bound (locals a 2) (words (heap a) (tier0 144)));[|discriminate Store].
  injection Store as Eq. subst w.
  split;[|intros;exact I]. intros args Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Selected. subst args.
  split;[discriminate|intros _ _].
  change (V.Span (heap a) (add (locals a 0) (W 1)) (sub (locals a 1) (W 1)) /\
          V.Span (heap a) (locals a 5) (locals a 6)).
  rewrite Loc. exact (conj Rest Keep).
Qed.

(** A reachable statement equal to the full worker body is reached at
    its entry. Strict substatements have smaller syntax trees. The only
    repeated statement in Reach is a While, and the two bodies start
    with Seq. *)
Fixpoint size c : nat := match c with
  | Seq a b | Ite _ a b => Datatypes.S ((size a + size b)%nat)
  | While _ a => Datatypes.S (size a)
  | _ => O
  end.
Definition Entry owner c s := forall fd, lookup P owner = Some fd ->
  (size c < size (body fd))%nat \/ (c = body fd /\ Input owner s).
Lemma smaller owner c s d t :
  Entry owner c s -> (size d < size c)%nat -> Entry owner d t.
Proof.
  intros Start Less fd Find. left.
  destruct (Start _ Find) as [Lt|[Eq _]];[lia|now rewrite <- Eq].
Qed.
Lemma iterate owner test c s t :
  Entry owner (While test c) s -> Entry owner (While test c) t.
Proof.
  intros Start fd Find. destruct (Start _ Find) as [Lt|[Eq _]];[left;exact Lt|].
  right. split;[exact Eq|]. split;intro Who;subst owner.
  - rewrite R.sle_code in Find. injection Find as Same. subst fd. discriminate Eq.
  - rewrite R.sls_code in Find. injection Find as Same. subst fd. discriminate Eq.
Qed.
Lemma at_body owner fd s :
  Entry owner (body fd) s -> lookup P owner = Some fd -> Input owner s.
Proof.
  intros Start Find. destruct (Start _ Find) as [Lt|[_ Arg]];[lia|exact Arg].
Qed.
Definition At n c s := match n with
  | O => True | Datatypes.S k => Scope k c s
  end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Definition Reads :=
  (forall k s, site "sl_memo" (Datatypes.S k) (body AguaCheckerSourceFn1515) s ->
    R.Replacement s) /\
  (forall k s, site "sls_memo" (Datatypes.S k) (body AguaCheckerSourceFn1525) s ->
    L.Lists (heap s) /\ R.Replacement s) /\
  (forall k s, site "rec_fire_levels" (Datatypes.S k) (body AguaCheckerSourceFn1397) s ->
    L.Lists (heap s) /\ Environment s).
Hypothesis Start : root <> "sle_go" /\ root <> "sls_go".
Hypothesis Inputs : Reads.

Lemma enter f n fd s :
  lookup P f = Some fd -> site f n (body fd) s -> Input f s ->
  At n (body fd) s /\ Entry f (body fd) s.
Proof.
  intros Find Path Arg. split.
  2:{ intros d Here. rewrite Find in Here. injection Here as Eq. subst d.
      right. exact (conj eq_refl Arg). }
  destruct n as [|k];[exact I|]. destruct (special f) eqn:Check.
  2:{ exact (plain _ _ _ (closed _ checked _ _ Find Check)). }
  unfold special in Check. apply orb_true_iff in Check as [Initial|Again].
  - apply orb_true_iff in Initial as [Fire|Memo].
    + apply String.eqb_eq in Fire. subst f. rewrite C.levels_code in Find.
      injection Find as Eq. subst fd. destruct (proj2 (proj2 Inputs) _ _ Path) as [Lists Src].
      exact (levels _ _ Lists Src).
    + apply String.eqb_eq in Memo. subst f. rewrite sls_memo_code in Find.
      injection Find as Eq. subst fd. destruct (proj1 (proj2 Inputs) _ _ Path) as [Lists Src].
      exact (memo _ _ Lists Src).
  - apply orb_true_iff in Again as [Env|List0].
    + apply String.eqb_eq in Env. subst f. rewrite R.sle_code in Find.
      injection Find as Eq. subst fd. exact (recursive_env _ _ Arg).
    + apply String.eqb_eq in List0. subst f. rewrite R.sls_code in Find.
      injection Find as Eq. subst fd. exact (recursive_list _ _ Arg).
Qed.
Lemma path owner n c s :
  site owner n c s -> At n c s /\ Entry owner c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - refine (enter _ _ _ _ Lookup (@Begin _ _ _ _ _ Lookup) _).
    destruct Start as [A B]. split;intro Eq;contradiction.
  - split;[exact (proj1 (proj1 IH))|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [size]. lia.
  - split;[exact (proj2 (proj1 IH) mid Prefix)|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [size]. lia.
  - split.
    + pose proof (proj1 IH value Guard) as Branch. destruct value;exact Branch.
    + refine (smaller _ _ _ _ _ (proj2 IH) _). destruct value;cbn [size];lia.
  - split;[exact (proj1 IH k s)|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [size]. lia.
  - split;[destruct k;[exact I|exact (proj1 IH)]|exact (iterate _ _ _ _ _ (proj2 IH))].
  - refine (enter _ _ _ _ Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) _).
    exact (proj1 IH _ Args).
Qed.
Theorem reads : R.ReadSites root fuel actual initial /\ Q.Rows root fuel actual initial.
Proof.
  split.
  - split;[exact (proj1 Inputs)|]. split;intros k s Path.
    + exact (proj1 (at_body _ _ _ (proj2 (path _ _ _ _ Path)) R.sle_code) eq_refl).
    + exact (proj2 (at_body _ _ _ (proj2 (path _ _ _ _ Path)) R.sls_code) eq_refl).
  - intros k s Path. exact (proj1 (proj2 (proj2 Inputs) _ _ Path)).
Qed.
End Root.
End AguaLPendingTempSliceCalls.
Print Assumptions AguaLPendingTempSliceCalls.reads.
