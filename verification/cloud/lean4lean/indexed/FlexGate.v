(** Experimental projection for proposals whose family parameter is
    first. A constructor gets only that parameter. A recursor gets the
    full parameter list. Successful admission still forces a single
    recursor without a free motive universe. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import CallReader Spectrum Unbounded JoinLevel LimitDecl
  LimitGate LimitProject MultiDecl MultiExample FlexDecl FlexLevel FlexBounds
  FlexSpectrum FlexExample.
From Joint Require DualPrefix MultiGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition aligned b c d f x y :=
  let ps := firstn 1 (decl_params f) in
  let head := EConst (decl_name b) (map LParam ps) in
  match subst_levels (decl_params b) (map LParam ps) (decl_type b), decl_type f with
  | EPi _ _ i (ESort _),
    EPi _ _ (EPi _ _ i' (EPi _ _ t (ESort _)) as m)
      (EPi _ _ l (EPi _ _ r (EPi _ _ i'' (EPi _ _ t' cod)))) =>
    expr_eqb i i' && expr_eqb i i'' &&
    expr_eqb t (EApp head (EBVar 0)) && expr_eqb t t' &&
    expr_eqb cod (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0)) &&
    matches_minor ps (decl_name b) c x 0 l &&
    matches_minor ps (decl_name b) d y 1 r &&
    matches_branch m l r x && matches_branch m l r y
  | _, _ => false
  end.

(** The constructor is nullary. After inserting the actual index and
    major into the codomain, only the motive and two minors remain free.
    Close those three binders using the domains in the recursor type. *)
Definition equation ps c f rule :=
  let n := length ps in
  let us := vlevel_params n in
  match vinstL (firstn 1 us) (vcv_type c), vcv_type f,
        CallReader.read ps 0 (rule_rhs rule) with
  | VApp _ i, VForallE m (VForallE l (VForallE r
      (VForallE _ (VForallE _ cod)))), Some body =>
    let major := VConst (vcv_name c) (firstn 1 us) in
    let rec := VConst (vcv_name f) us in
    let start := VApp (VApp (VApp rec (VBVar 2)) (VBVar 1)) (VBVar 0) in
    let lhs := VApp (VApp start i) major in
    let ty := vinst0 (vinst cod i 1) major in
    Some (Build_VDefEq n (VLam m (VLam l (VLam r lhs))) body
      (VForallE m (VForallE l (VForallE r ty))))
  | _, _, _ => None
  end.

Definition read_rec b c d L' R' f :=
  match LimitGate.signature f, decl_kind_of f with
  | Some F', DRecursor (Build_recursor_data [owner] 0 1 1 2 [x;y] false false) =>
    if name_eqb owner (decl_name b) && Nat.leb 1 (vcv_uvars F') &&
       aligned b c d f x y then
      match equation (decl_params f) L' F' x,
            equation (decl_params f) R' F' y with
      | Some p, Some q => Some (F',[p;q])
      | _, _ => None
      end
    else None
  | _, _ => None
  end.

Fixpoint gather b c d L' R' fs :=
  match fs with
  | [] => Some ([],[])
  | f::rest =>
    match read_rec b c d L' R' f, gather b c d L' R' rest with
    | Some (sig,eqs), Some (sigs,more) => Some (sig::sigs,eqs ++ more)
    | _, _ => None
    end
  end.

Definition project b c d fs :=
  match LimitGate.signature b, LimitGate.signature c, LimitGate.signature d with
  | Some B', Some L', Some R' =>
    if Nat.eqb (vcv_uvars B') 1 && Nat.eqb (vcv_uvars L') 1 &&
       Nat.eqb (vcv_uvars R') 1 then
      match gather b c d L' R' fs with
      | Some (sigs,eqs) => Some (Build_VInductDecl (vcv_uvars B') 0
          [Build_VInductiveType B' [L';R']] sigs eqs)
      | None => None
      end
    else None
  | _, _, _ => None
  end.


Definition alt n v :=
  let d := recAt [alpha;beta] v in
  Build_declaration n (decl_params d) (decl_type d)
    (decl_value d) (decl_kind_of d) (decl_hints d).
Definition raisedOne := recAt [alpha] (LSucc LZero).
Definition submitted v := [raisedOne;alt nameG v].
Definition variable := LParam beta.
Definition choice := LIMax variable u.

Theorem actual :
  project indB ctorL ctorR [small] =
    Some (FlexDecl.block extras [(nameF,VLZero)]) /\
  project indB ctorL ctorR (submitted (LIMax (LSucc (LSucc (LSucc (LSucc LZero)))) u)) =
    Some (FlexDecl.block extras capped) /\
  project indB ctorL ctorR (submitted (LIMax (LSucc u) u)) =
    Some (FlexDecl.block extras both) /\
  project indB ctorL ctorR (submitted choice) =
    Some (FlexDecl.block extras unlocked).
Proof. repeat split; reflexivity. Qed.

Theorem rejected n v :
  attempt n (submitted v) = failure n /\
  attempt n [alt nameF v] = failure n.
Proof. destruct n as [|[|n]]; split; reflexivity. Qed.

Lemma keeps_arity f sig eqs : read_rec indB ctorL ctorR lVal rVal f = Some (sig,eqs) ->
  vcv_uvars sig = length (decl_params f).
Proof.
  unfold read_rec, LimitGate.signature.
  destruct (CallReader.read (decl_params f) 0 (decl_type f)) as [ty|]; [|discriminate].
  cbn [option_map].
  repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try discriminate
  end.
  injection 1 as <- _. reflexivity.
Qed.

Lemma projected_one f K rs :
  project indB ctorL ctorR [f] = Some (FlexDecl.block K rs) ->
  exists n v, rs = [(n,v)] /\ S (K n) = length (decl_params f).
Proof.
  unfold project. destruct project_signatures as [b [l r]]. rewrite b,l,r.
  cbn [vcv_uvars bVal lVal rVal val vcv_const vc_uvars Nat.eqb andb gather].
  destruct (read_rec indB ctorL ctorR lVal rVal f) as [[s es]|] eqn:read; [|discriminate].
  intro p. injection p as p _.
  change ([s] = map (FlexDecl.signature K) rs) in p.
  destruct rs as [|[n v] [|d rest]]; try discriminate.
  injection p as e. exists n,v. split; [reflexivity|].
  pose proof (keeps_arity read) as ar. now rewrite e in ar.
Qed.

Theorem admission_obstruction prior fuel recs ds K rs :
  valid K rs -> project indB ctorL ctorR recs = Some (FlexDecl.block K rs) ->
  admit_inductive fuel prior [indB] [ctorL;ctorR] recs = Accept ds ->
  ~ collapsed (world K rs).
Proof.
  intros ok proj h. apply (no_total ok).
  destruct (proj1 (DualPrefix.transport _ _ _ _) h) as [_ [yes _]].
  destruct (submitted_small yes) as (f & p & -> & _ & ps & _).
  destruct (projected_one proj) as (n & v & -> & ar).
  rewrite ps in ar. injection ar as ar.
  intros [_ [m [t [[e|[]] growth]]]]. injection e as <- <-.
  pose proof (proj2 ok n v (or_introl eq_refl)) as w.
  apply (proj1 (free_iff w) growth). rewrite ar in *.
  intros x xs. exact (FibreLevel.first_entry w (x::xs)).
Qed.

Print Assumptions actual.
Print Assumptions rejected.
Print Assumptions keeps_arity.
Print Assumptions projected_one.
Print Assumptions admission_obstruction.
