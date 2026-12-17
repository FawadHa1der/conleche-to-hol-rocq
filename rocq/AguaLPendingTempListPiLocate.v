(** An initial (not recursive) promote_l_pool call in pls_arm must
    have just read ls_node on a scratch handle. The only caller of
    pls_arm has already rejected the persistent and memo-hit exits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLArenaSchemaArrays
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSlicePromote AguaLPendingSliceDirect AguaLPendingPinReadLevel
  AguaLPendingExprRows AguaLPendingTempHandles AguaLPendingTempListRead
  AguaLReadOnlyCalls AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLArenaSchemaArrays
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempHandles AguaLReadOnlyCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiLocate.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingTempListRead.
Lemma caller : lookup P "promote_ls" = Some AguaCheckerSourceFn1346.
Proof. reflexivity. Qed.
Definition special owner :=
  String.eqb owner "pls_arm" || String.eqb owner "promote_ls".
Fixpoint quiet owner c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "pls_arm") &&
      negb (String.eqb owner "pls_arm" && String.eqb f "promote_l_pool")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet f (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Earlier k m src n :=
  exists s vs,
    At "pls_arm" (Datatypes.S k) (Call [2%nat;3%nat] "ls_node" [Var 1]) s /\
    Low (locals s 1) /\ E.Tier (locals s 1) = W 1 /\
    invoke P (exec P k) "ls_node" [locals s 1] s = Ok (vs,s) /\
    m = heap s /\ src = hd (W 0) vs /\ n = hd (W 0) (tl vs).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es =>
      (f = "pls_arm" -> forall vs, evalArgs es s = Ok vs -> E.Tier (localsInit vs 1) = W 1) /\
      (owner = "pls_arm" -> f = "promote_l_pool" ->
        locals s 4 = poolTop (heap s) /\ Earlier k (heap s) (locals s 2) (locals s 3))
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - apply andb_true_iff in Safe as [A B]. split.
    + intro Eq. subst f. discriminate A.
    + intros Eq Call. subst owner f. discriminate B.
Qed.
Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac proceed t H := split;[apply plain;reflexivity|];intros t H _.
Local Ltac next t H :=
  let Eq := fresh "Eq" in cbn [step evalE bind] in H; injection H as Eq; subst t.
Local Lemma pass owner k test tail s :
  (evalC test s = Ok false -> Scope owner k tail s) ->
  Scope owner k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step evalE bind] in Run;
    [discriminate Run| |discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.
Local Lemma miss owner k test es tail s :
  (evalC test s = Ok false -> Scope owner k tail s) ->
  Scope owner k (Seq (Ite test (Return es) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step bind] in Run;[| |discriminate Run].
  - destruct (evalArgs es s); discriminate Run.
  - injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.
Lemma promote k s : Scope "promote_ls" k (body AguaCheckerSourceFn1346) s.
Proof.
  cbn [body AguaCheckerSourceFn1346]. apply miss. intro Lower.
  change (Ok (X64Words.eqb (E.Tier (locals s 1)) (W 0)) = Ok false) in Lower.
  injection Lower as Tag. apply X64Words.eqb_false in Tag.
  destruct (tier_small_cases _ (E.small (locals s 1))) as [Bad|High];[contradiction|].
  proceed mid Find.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Find)
    as (args & values & u & Args & Call & Done). subst mid.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back.
  apply miss. intro Miss. split;[|intros;apply plain;reflexivity]. split;[|discriminate].
  intros _ vs Eval. cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Eval.
  rewrite Back in Eval. injection Eval as Eq. subst vs. exact High.
Qed.
Lemma arm k s :
  E.Tier (locals s 1) = W 1 -> Scope "pls_arm" k (body AguaCheckerSourceFn1303) s.
Proof.
  intro High. cbn [body AguaCheckerSourceFn1303]. apply pass. intro Limit.
  change (Ok (U (W 4294967295) <? U (locals s 1)) = Ok false) in Limit.
  assert (Max : U (W 4294967295) = 4294967295) by (rewrite U_W;reflexivity).
  rewrite Max in Limit.
  injection Limit as Fits. apply Z.ltb_ge in Fits.
  split;[apply plain;reflexivity|]. intros mid Read Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Read)
    as (args & values & u & Args & Call & Done).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args mid.
  pose proof (read_only_call _ P k "ls_node" [locals s 1] s values u D.closed eq_refl Call) as Same.
  subst u.
  proceed c Top. rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Top).
  proceed d Tier. next d Tier. proceed e Index. next e Index.
  apply pass. intro Enough. apply pass. intro Space.
  split;[|intros;apply plain;reflexivity]. split;[discriminate|].
  intros _ _. split;[reflexivity|].
  exists s,values. split;[exact Path|]. split.
  - unfold Low. lia.
  - exact (conj High (conj Call (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
Definition Active owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma path owner n c s : At owner n c s -> Active owner n c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - assert (Quiet : quiet "check_a" (body fd) = true).
    { pose proof (closed _ checked _ _ Lookup) as Good.
      apply orb_true_iff in Good as [Bad|Clear]; [discriminate Bad|exact Clear]. }
    destruct abiFuelM;[exact I|exact (plain _ _ _ _ Quiet)].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Lists|Promote].
    + apply String.eqb_eq in Lists. subst f. rewrite AguaLPendingSlicePromote.code in Lookup.
      injection Lookup as Eq. subst fd. apply arm. exact (proj1 IH eq_refl values Args).
    + apply String.eqb_eq in Promote. subst f. rewrite caller in Lookup.
      injection Lookup as Eq. subst fd. exact (promote _ _).
Qed.
Theorem origin k start :
  At "pls_arm" (Datatypes.S k) AguaLPendingSlicePromote.promote start ->
  locals start 4 = poolTop (heap start) /\
  Earlier k (heap start) (locals start 2) (locals start 3).
Proof. intro Path. exact (proj2 (path _ _ _ _ Path) eq_refl eq_refl). Qed.
End Actual.
End AguaLPendingTempListPiLocate.
Print Assumptions AguaLPendingTempListPiLocate.origin.
