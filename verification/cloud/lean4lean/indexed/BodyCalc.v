(** Executable sufficient conditions for checked inference. Products
    and sorts must be exposed without reducing. The application
    comparison is a parameter so a fast positive test can be separated
    from the larger fragment on which a successful run is meaningful. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker.
From Joint Require Import CrossBase Generated.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition exposed ps t :=
  match t with
  | Some (ESort v) =>
      match check_level ps v with Accept _ => Some v | _ => None end
  | _ => None
  end.

Fixpoint grade (cmp:expr -> expr -> bool) ds ps (bs:list binding) (e:expr) : option expr :=
  match e with
  | EBVar i => option_map (fun b => lift (S i) 0 (binding_type b)) (nth_error bs i)
  | ESort u => match check_level ps u with
               | Accept _ => Some (ESort (LSucc u)) | _ => None end
  | EConst n us =>
      match get_constant ds ps n us with
      | Accept d => Some (instantiate_levels (decl_params d) us (decl_type d))
      | _ => None
      end
  | EApp f x =>
      match grade cmp ds ps bs f, grade cmp ds ps bs x with
      | Some (EPi _ _ A B), Some T => if cmp A T then Some (instantiate B x) else None
      | _, _ => None
      end
  | ELam n bi A b =>
      match exposed ps (grade cmp ds ps bs A) with
      | Some _ => option_map (EPi n bi A) (grade cmp ds ps (Build_binding A None :: bs) b)
      | _ => None
      end
  | EPi _ _ A B =>
      match exposed ps (grade cmp ds ps bs A),
            exposed ps (grade cmp ds ps (Build_binding A None :: bs) B) with
      | Some u, Some v => Some (ESort (LIMax u v))
      | _, _ => None
      end
  | _ => None
  end.

Lemma exposed_ok ps t v : exposed ps t = Some v ->
  t = Some (ESort v) /\ check_level ps v = Accept tt.
Proof.
  destruct t as [[]|]; try discriminate. unfold exposed.
  destruct (check_level ps l) as [[]| |] eqn:h; try discriminate.
  injection 1 as <-. auto.
Qed.

Lemma compare_fast k ds ps g e A T : core_alpha_eq A T = true ->
  application_type_defeq (checker (S k) ds ps) g e A T = Accept true.
Proof.
  intro h. unfold application_type_defeq.
  destruct (EagerPolicy.is_eager_reduce_argument e); [|now apply defeq_alpha].
  change (defeq_step (checker_mode EagerPolicy.EagerReduction k ds ps) k ds ps g A T =
    Accept true).
  unfold defeq_step,core_quick. now rewrite h.
Qed.

(** This fuel bound is independent of expression size. Recursive
    descent on the expression reuses the same checker methods. *)
Theorem fast k ds ps e : forall g ty,
  grade core_alpha_eq ds ps (bound_context g) e = Some ty ->
  infer (S (S k)) ds ps g e = Accept ty.
Proof.
  induction e; intros g ty h; cbn [grade] in h; try discriminate;
    rewrite infer_step_eq;
    try (setoid_rewrite infer_step_eq in IHe1; setoid_rewrite infer_step_eq in IHe2);
    cbn [infer_step].
  - destruct (nth_error (bound_context g) n); [now injection h as <-|discriminate].
  - destruct (check_level ps l); [now injection h as <-|discriminate..].
  - destruct (get_constant ds ps n l); [now injection h as <-|discriminate..].
  - destruct (grade core_alpha_eq ds ps (bound_context g) e1) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (grade core_alpha_eq ds ps (bound_context g) e2) as [t|] eqn:x;
      [|discriminate].
    destruct (core_alpha_eq A t) eqn:c; [|discriminate]. injection h as <-.
    rewrite (IHe1 g _ f). cbn [Syntax.bind].
    rewrite whnf_pi, (IHe2 g _ x). cbn [Syntax.bind].
    rewrite (compare_fast k ds ps g e2 c).
    reflexivity.
  - destruct (exposed ps (grade core_alpha_eq ds ps (bound_context g) e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a l].
    destruct (grade core_alpha_eq ds ps (Build_binding e1 None :: bound_context g) e2)
      as [t|] eqn:b'; [|discriminate]. injection h as <-.
    rewrite (IHe1 g _ a). cbn [Syntax.bind].
    rewrite (whnf_sort k ds g l), (IHe2 (push_binding g e1 None) _ b').
    reflexivity.
  - destruct (exposed ps (grade core_alpha_eq ds ps (bound_context g) e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a l].
    destruct (exposed ps (grade core_alpha_eq ds ps (Build_binding e1 None :: bound_context g) e2))
      as [v|] eqn:b'; [|discriminate]. apply exposed_ok in b' as [b' m].
    injection h as <-.
    rewrite (IHe1 g _ a). cbn [Syntax.bind].
    rewrite (whnf_sort k ds g l), (IHe2 (push_binding g e1 None) _ b'). cbn [Syntax.bind].
    rewrite (whnf_sort k ds (push_binding g e1 None) m). reflexivity.
Qed.

(** No assumptions about successful conversion are needed to identify
    the returned type once the shape of the derivation is fixed. *)
Theorem agrees cmp fuel ds ps e : forall g ty z,
  grade cmp ds ps (bound_context g) e = Some ty ->
  infer fuel ds ps g e = Accept z -> z = ty.
Proof.
  destruct fuel as [|k]; [discriminate|].
  induction e; intros g ty z h ok; cbn [grade] in h; try discriminate;
    rewrite infer_step_eq in ok; cbn [infer_step] in ok.
  - destruct (nth_error (bound_context g) n); [now injection h as <-; injection ok|discriminate].
  - destruct (check_level ps l); [now injection h as <-;injection ok|discriminate..].
  - destruct (get_constant ds ps n l); [now injection h as <-;injection ok|discriminate..].
  - destruct (grade cmp ds ps (bound_context g) e1) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (grade cmp ds ps (bound_context g) e2) as [t|] eqn:x;
      [|discriminate].
    destruct (cmp A t); [|discriminate]. injection h as <-.
    apply accepted_bind in ok as [r [op ok]].
    rewrite (IHe1 g _ _ f op) in ok.
    destruct k as [|k]; [discriminate|].
    rewrite whnf_pi in ok. cbn [Syntax.bind] in ok.
    apply accepted_bind in ok as [_ [_ ok]]. now injection ok.
  - destruct (exposed ps (grade cmp ds ps (bound_context g) e1)); [|discriminate].
    destruct (grade cmp ds ps (Build_binding e1 None :: bound_context g) e2)
      as [t|] eqn:b'; [|discriminate]. injection h as <-.
    apply accepted_bind in ok as [_ [_ ok]].
    apply accepted_bind in ok as [r [bt ok]]. injection ok as <-.
    now rewrite (IHe2 (push_binding g e1 None) _ _ b' bt).
  - destruct (exposed ps (grade cmp ds ps (bound_context g) e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a l].
    destruct (exposed ps (grade cmp ds ps (Build_binding e1 None :: bound_context g) e2))
      as [v|] eqn:b'; [|discriminate]. apply exposed_ok in b' as [b' m].
    injection h as <-.
    apply accepted_bind in ok as [r [dom ok]].
    rewrite (IHe1 g _ _ a dom) in ok.
    destruct k as [|k]; [discriminate|].
    rewrite (whnf_sort k ds g l) in ok. cbn [Syntax.bind] in ok.
    apply accepted_bind in ok as [s [cod ok]].
    rewrite (IHe2 (push_binding g e1 None) _ _ b' cod),
      (whnf_sort k ds (push_binding g e1 None) m) in ok. now injection ok.
Qed.

Print Assumptions exposed_ok.
Print Assumptions compare_fast.
Print Assumptions fast.
Print Assumptions agrees.
