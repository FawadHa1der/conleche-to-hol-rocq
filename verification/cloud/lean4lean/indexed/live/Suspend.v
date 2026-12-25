(** A definition can accept its argument yet expose neither that argument
    nor a neutral word. Recognize heads which are values after one beta. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Bare Alarm Chronology.
From Live Require Import Resume.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition frozen y :=
  match y with
  | ELam _ _ _ _ | EPi _ _ _ _ | ELit (LitNat _) | ESort LZero=>true
  | _=>false
  end.
Definition peek env n :=
  match find_decl n env with
  | Some (Build_declaration _ [] _ (Some (ELam _ _ _ y)) DDefinition _)=>
      if frozen y then Some y else None
  | _=>None end.

Lemma expose env n y : peek env n=Some y ->
  read env n=None /\ frozen y=true /\
  exists i ty h j b a, find_decl n env=Some (row i ty h (Some (ELam j b a y))).
Proof.
  unfold peek,read. destruct (find_decl n env) as [[i ps ty v k h]|];[|discriminate].
  destruct ps,v;try discriminate. destruct e,k;try discriminate.
  match goal with |-context [frozen ?z]=>destruct (frozen z) eqn:fr end;[|discriminate].
  intro ok. injection ok as ->. split.
  - destruct y;try discriminate;reflexivity.
  - split;[assumption|]. repeat eexists.
Qed.

Lemma extend env n y f rs out : check_declarations f env rs=Accept out ->
  peek env n=Some y -> peek out n=Some y.
Proof.
  intros ok hit. destruct (@expose env n y hit) as (_&_&i&ty&h&j&b&a&get).
  unfold peek in *. rewrite (proj1 (@Chronology.earlier f env rs out ok n _ get)).
  now rewrite get in hit.
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma beta m f j b a y t : frozen y=true ->
  run (S m) (S f) (EApp (ELam j b a y) t)=Accept (instantiate_many y [t]).
Proof.
  destruct y;try discriminate;try reflexivity;[destruct l|destruct l];try discriminate;reflexivity.
Qed.

Lemma last p m f n y t : peek env n=Some y -> safe t ->
  run m f (start p (call n t))=
  if (1<?m) && enter p f then Accept (instantiate_many y [t]) else Decline OutOfFuel.
Proof.
  intros get guard. destruct (@expose env n y get) as (_&fr&i&ty&h&j&b&a&hit).
  destruct m as [|m];[reflexivity|]. cbn [run_whnf_rounds].
  rewrite (@HeadStep.first mode env ps g n i ty h _ hit f p t guard).
  destruct m as [|m],p,f as [|[|f]];try reflexivity;now apply beta.
Qed.

Definition answer m fuel (ds:list name) y t : result expr :=
  if (S (length ds)<?m) && (HeadExact.price ds<=?fuel)
  then Accept (instantiate_many y [t]) else Decline OutOfFuel.

Lemma charge m f ds y t :
  (if paid false (length ds) f then
     if (1<?m-length ds) && enter (Bare.gate false (length ds)) f
     then Accept (instantiate_many y [t]) else Decline OutOfFuel
   else Decline OutOfFuel)=answer m (S f) ds y t.
Proof.
  unfold answer. assert (same:(1<?m-length ds)=(S (length ds)<?m)).
  { apply Bool.eq_true_iff_eq. rewrite !Nat.ltb_lt. lia. }
  rewrite same. destruct (S (length ds)<?m),ds as [|n [|j ds]],f as [|[|f]];reflexivity.
Qed.

Theorem rounds w ds n t y x m f :
  decide env w=Some (ds,n::t) -> peek env n=Some y -> safe x ->
  run m f (wrap w x)=answer m (S f) ds y (wrap t x).
Proof.
  intros hit get guard. apply HeadDecision.finite_iff in hit as [path fin].
  rewrite (@resume mode env ps g w ds (n::t) path fin false m f x
    : run m f (wrap w x)=_).
  rewrite (@Bare.no_hooks env x w ds _ guard). unfold jump.
  change (wrap (n::t) x) with (call n (wrap t x)).
  rewrite (@last _ _ _ _ _ _ get (safe_tail t guard)). apply charge.
Qed.

Theorem method w ds n t y x fuel :
  decide env w=Some (ds,n::t) -> peek env n=Some y -> safe x ->
  whnf_method (checker_mode mode fuel env ps) g (wrap w x)=
    answer (whnf_round_limit mode) fuel ds y (wrap t x).
Proof.
  intros hit get guard. destruct fuel as [|f].
  - unfold answer. destruct (_<?_),ds;reflexivity.
  - exact (@rounds w ds n t y x _ f hit get guard).
Qed.
End Run.

Theorem public env w ds n t y x fuel ps g :
  decide env w=Some (ds,n::t) -> peek env n=Some y -> safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=answer normal_whnf_rounds fuel ds y (wrap t x).
Proof.
  intros hit get guard ok. destruct fuel as [|f].
  - unfold answer. destruct (_<?_),ds;reflexivity.
  - unfold whnf,checker. rewrite HeadExact.supported,ok.
    exact (@method NormalReduction env ps g w ds n t y x (S f) hit get guard).
Qed.

Print Assumptions expose.
Print Assumptions extend.
Print Assumptions beta.
Print Assumptions last.
Print Assumptions charge.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
