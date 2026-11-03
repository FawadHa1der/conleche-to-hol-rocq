(** The ordinary/mutual/reflexive cases of the source positivity derivation.
    [nestPos_flat_deriv] extracts this syntactic derivation from the existing
    complete executable walker when its returned kind is flat. This does not
    change the walker's acceptance or claim coverage of nested containers. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module FlatPositivity.
Import BlockInstallation BlockPositivity.

Lemma nestContNew_nested : forall ctx ops env rec prog kb n us ds np cty st k st',
  nestContNew ctx ops env rec prog kb n us ds np cty st = ret (k,st') ->
  exists b, k = Nested b.
Proof.
  intros ctx ops env rec prog kb n us ds np cty st k st' h; unfold nestContNew in h.
  apply bind_ok in h as [grp [hg h]]; apply bind_ok in h as [out [ho h]].
  inversion h; eauto.
Qed.
Lemma nestContKey_nested : forall ctx ops env rec prog kb n us ds np cty st k st',
  nestContKey ctx ops env rec prog kb n us ds np cty st = ret (k,st') ->
  exists b, k = Nested b.
Proof.
  intros ctx ops env rec prog kb n us ds np cty st k st' h; unfold nestContKey in h.
  destruct (existsb (keyEq (mkNestKey n us ds)) (stateActive st)); [discriminate|].
  destruct (rootParams ctx ds && existsb (keyEq (mkNestKey n us ds)) (stateKeys st)).
  - inversion h; eauto.
  - eapply nestContNew_nested; exact h.
Qed.
Lemma nestCont_nested : forall ctx ops env rec prog kb n us args st k st',
  nestCont ctx ops env rec prog kb n us args st = ret (k,st') ->
  exists b, k = Nested b.
Proof.
  intros ctx ops env rec prog kb n us args st k st' h; unfold nestCont in h.
  apply bind_ok in h as [q [hq h]]; apply bind_ok in h as [[] [h1 h]].
  apply bind_ok in h as [[] [h2 h]]; apply bind_ok in h as [[] [h3 h]].
  apply bind_ok in h as [ni [hi h]]; apply bind_ok in h as [[] [h4 h]].
  eapply nestContKey_nested; exact h.
Qed.

Definition nestLeaf ops env ctx (rec : Walk) prog (dep kb : nat) w st : Result (NestFieldKind*(Expr*NestState)) :=
  let args := getAppArgs w in let hi := hiAt ctx (length prog) in
  match getAppFn w with
  | EFVar i _ =>
    h <- unwrap Invalid NonValidOccurrence (nestHoleAt ctx prog i) ;;
    guard (forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi x)) args &&
      (length args + length (keyArgs (holeKey h)) =? nestArity ctx (keyName (holeKey h)))) Invalid NonValidOccurrence ;;
    ret ((if i <? hiAt ctx 0 then (if kb =? 0 then Recursive (i-ctxNumParams ctx) else Reflexive (i-ctxNumParams ctx)) else InProgress),(w,st))
  | EConst n us =>
    guard (negb (Name_mem n (ctxNames ctx))) Invalid NonValidOccurrence ;;
    q <- nestCont ctx ops env rec prog kb n us args st ;; ret (fst q,(w,snd q))
  | _ => fail Invalid NonValidOccurrence end.

Theorem nestLeaf_flat : forall ops env ctx rec prog dep kb w st k nf st',
  nestLeaf ops env ctx rec prog dep kb w st = ret (k,(nf,st')) -> kindFlat k = true ->
  exists i ty h,
    getAppFn w = EFVar i ty /\ nestHoleAt ctx prog i = Some h /\
    forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) x)) (getAppArgs w) = true /\
    length (getAppArgs w)+length (keyArgs (holeKey h)) = nestArity ctx (keyName (holeKey h)) /\
    i < hiAt ctx 0 /\
    k = (if kb =? 0 then Recursive (i-ctxNumParams ctx) else Reflexive (i-ctxNumParams ctx)) /\ nf = w /\ st' = st.
Proof.
  intros ops env ctx rec prog dep kb w st k nf st' h hf; unfold nestLeaf in h.
  destruct (getAppFn w) eqn:hfn; try discriminate.
  - apply bind_ok in h as [hole [hh h]]; apply bind_ok in h as [[] [hg h]].
    apply unwrap_ok in hh; apply guard_ok in hg as [hg _]; apply andb_true_iff in hg as [ha har].
    apply Nat.eqb_eq in har. destruct (n <? hiAt ctx 0) eqn:hn.
    + apply Nat.ltb_lt in hn; inversion h; subst; exists n,e,hole; repeat split; assumption || reflexivity.
    + inversion h; subst; discriminate.
  - apply bind_ok in h as [[] [hg h]]; apply bind_ok in h as [[kin out] [hc h]].
    inversion h; subst; apply nestCont_nested in hc as [b ->]; discriminate.
Qed.

Section Derivation.
Variables (ops : CheckerOps) (env : Env) (ctx : NestCtx) (prog : list NestHole).
Inductive FlatD : nat -> nat -> Expr -> NestFieldKind -> Expr -> Prop :=
  | flat_const : forall dep kb e w,
      opWhnf ops env dep e = ret w ->
      nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) w = false ->
      FlatD dep kb e Ordinary
        (if nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) e then w else e)
  | flat_pi : forall dep kb e a b k nf,
      opWhnf ops env dep e = ret (EForall a b) ->
      nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) (EForall a b) = true ->
      nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) a = false ->
      FlatD (S dep) (S kb) (instantiate1 b (EFVar dep a) 0) k nf ->
      FlatD dep kb e k (EForall a (abstract1 nf dep 0))
  | flat_hole : forall dep kb e w i ty h,
      opWhnf ops env dep e = ret w ->
      nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) w = true ->
      getAppFn w = EFVar i ty -> nestHoleAt ctx prog i = Some h ->
      forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) x)) (getAppArgs w) = true ->
      length (getAppArgs w)+length (keyArgs (holeKey h)) = nestArity ctx (keyName (holeKey h)) ->
      i < hiAt ctx 0 ->
      FlatD dep kb e (if kb =? 0 then Recursive (i-ctxNumParams ctx) else Reflexive (i-ctxNumParams ctx)) w.

Theorem nestPos_flat_deriv : forall fuel dep kb e st k nf st',
  nestPos ops env ctx fuel prog dep kb e st = ret (k,(nf,st')) -> kindFlat k = true ->
  FlatD dep kb e k nf.
Proof.
  induction fuel as [|fuel IH]; intros dep kb e st k nf st' h hk; [discriminate|].
  cbn [nestPos] in h. apply bind_ok in h as [w [hw h]].
  destruct (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) w) eqn:ho; simpl in h.
  - destruct w.
    all: try match type of h with context[getAppFn ?w] =>
      change (nestLeaf ops env ctx (nestPos ops env ctx fuel) prog dep kb w st = ret (k,(nf,st'))) in h;
      destruct (nestLeaf_flat _ _ _ _ _ _ _ _ _ _ _ _ h hk)
        as [i [ty [hole [hfn [hh [ha [har [hi [he [hn hs]]]]]]]]]];
      subst k nf st'; eapply flat_hole; eauto end.
    apply bind_ok in h as [[] [ha h]]; apply guard_ok in ha as [ha _]; apply negb_true_iff in ha.
    apply bind_ok in h as [[kin [body out]] [hb h]]; inversion h; subst k nf st'.
    eapply flat_pi; [exact hw|exact ho|exact ha|]. eapply IH; eauto.
  - inversion h; subst; eapply flat_const; eauto.
Qed.
End Derivation.
End FlatPositivity.
Print Assumptions FlatPositivity.nestPos_flat_deriv.
