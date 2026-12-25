(** Substituting for the surrounding parameter can lengthen the
    visible lambda prefix, even when the original spine is headed
    by a literal lambda. Protect exactly the risky stopping case. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Joint Require ArrowReader.
From Front Require Import HeadStep.
From Bridge Require Chronology.
From Zeta Require Swap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma block x vs b i :
  subst i x (subst_many i vs b)=
  subst_many i (map (subst 0 x) vs) (subst (length vs+i) x b).
Proof.
  induction vs as [|v vs ih] in i|-*.
  - now rewrite !subst_many_nil.
  - cbn [length map]. rewrite !ArrowReader.many_cons,Swap.exchange,ih.
    now rewrite Nat.add_succ_r.
Qed.

Lemma opening x vs b :
  instantiate (instantiate_many b vs) x =
  instantiate_many (subst (length vs) x b) (map (subst 0 x) vs).
Proof.
  pose proof (@block x vs b 0) as eq. rewrite Nat.add_0_r in eq.
  destruct vs;[reflexivity|exact eq].
Qed.

Lemma apps x h xs :
  subst 0 x (core_apps h xs)=core_apps (subst 0 x h) (map (subst 0 x) xs).
Proof.
  induction xs as [|a xs ih] in h|-*;[reflexivity|exact (ih (EApp h a))].
Qed.

Fixpoint guarded (h:expr) (args:list expr) (d:nat) :=
  match args with
  | []=>true
  | _::xs=>match h with
    | ELam _ _ _ b=>guarded b xs (S d)
    | EBVar i=>negb (i=?d)
    | _=>true end
  end.

Lemma finish h vs : core_beta_collect h [] vs=instantiate_many h vs.
Proof. now destruct h. Qed.

Lemma neutral h a xs vs :
  (match h with ELam _ _ _ _=>false | _=>true end)=true ->
  core_beta_collect h (a::xs) vs=core_apps (instantiate_many h vs) (a::xs).
Proof. destruct h;try reflexivity;discriminate. Qed.

Lemma collect x h args vs : guarded h args (length vs)=true ->
  instantiate (core_beta_collect h args vs) x =
  core_beta_collect (subst (length vs) x h) (map (subst 0 x) args) (map (subst 0 x) vs).
Proof.
  induction args as [|a args ih] in h,vs|-*.
  - cbn [map]. rewrite !finish. intros. apply opening.
  - destruct h;intro ok.
    all: try solve [exact (ih h2 (a::vs) ok)].
    all: cbn [map];rewrite neutral by reflexivity;
      unfold instantiate at 1;rewrite apps;
      pose proof (@opening x vs) as commute;unfold instantiate in commute;
      rewrite commute; symmetry;apply neutral;try reflexivity.
    cbn [guarded] in ok. apply negb_true_iff in ok. cbn [subst]. now rewrite ok.
Qed.

Lemma spine h xs rest :
  core_spine (core_apps h xs) rest=core_spine h (xs++rest).
Proof.
  induction xs as [|a xs ih] in h,rest|-*;[reflexivity|].
  change (core_spine (core_apps (EApp h a) xs) rest=core_spine h ((a::xs)++rest)). rewrite ih. reflexivity.
Qed.

Lemma rebuild e xs : let '(h,args):=core_spine e xs in core_apps h args=core_apps e xs.
Proof. induction e in xs|-*;try reflexivity. exact (IHe1 (e2::xs)). Qed.

Lemma nonempty h a xs : exists f v,core_apps h (a::xs)=EApp f v.
Proof.
  induction xs as [|b xs ih] in h,a|-*.
  - now exists h,a.
  - exact (ih (EApp h a) b).
Qed.

Definition next y :=
  match y with
  | EMData z=>Some z
  | ELet _ _ v b _=>Some (instantiate b v)
  | EApp _ _=>match core_spine y [] with
    | (ELam n bi A b,a::xs)=>
        if guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
    | _=>None end
  | _=>None end.
Fixpoint reduce k y :=
  match k with
  | 0=>y
  | S m=>match next y with None=>y | Some z=>EMData (reduce m z) end
  end.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (cheap:bool).
Local Abbreviation local f := (whnf_core_method (checker_mode mode f env ps) cheap g).

Lemma batch n bi A b a xs f :
  local (S f) (core_apps (ELam n bi A b) (a::xs)) =
  local f (core_beta (ELam n bi A b) (a::xs)).
Proof.
  destruct (nonempty (ELam n bi A b) a xs) as (u & v & eq).
  change (whnf_core_step (checker_mode mode f env ps) f env ps cheap g
           (core_apps (ELam n bi A b) (a::xs))=local f (core_beta (ELam n bi A b) (a::xs))).
  rewrite eq. unfold whnf_core_step. rewrite <-eq,spine,app_nil_r. destruct f;reflexivity.
Qed.

Lemma single y z t f : next y=Some z ->
  local (S f) (instantiate y t)=local f (instantiate z t).
Proof.
  destruct y;try discriminate.
  - pose proof (rebuild (EApp y1 y2) []) as back.
    change (match core_spine (EApp y1 y2) [] with
       | (ELam n bi A b,a::xs)=>if guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
       | _=>None end=Some z -> local (S f) (instantiate (EApp y1 y2) t)=local f (instantiate z t)).
    destruct (core_spine (EApp y1 y2) []) as [h args]. destruct h;try discriminate.
    destruct args as [|a xs];[discriminate|].
    match goal with |- context[if guarded ?b xs 1 then _ else _]=>destruct (guarded b xs 1) eqn:ok end;[|discriminate].
    injection 1 as <-. cbn [core_apps fold_left] in back.
    change (core_apps (ELam n b h1 h2) (a::xs)=EApp y1 y2) in back.
    rewrite <-back. unfold instantiate at 1. rewrite apps. cbn [subst map]. rewrite batch.
    symmetry. f_equal. exact (@collect t (ELam n b h1 h2) (a::xs) [] ok).
  - injection 1 as <-. unfold instantiate. rewrite Swap.exchange. reflexivity.
  - injection 1 as <-. reflexivity.
Qed.

Theorem inside k y t f :
  local f (instantiate y t)=local f (instantiate (reduce k y) t).
Proof.
  induction k as [|k ih] in f,y|-*;[reflexivity|].
  cbn [reduce]. destruct (next y) as [z|] eqn:hit;[|reflexivity].
  destruct f as [|f];[reflexivity|]. rewrite (@single _ _ _ _ hit). exact (ih z f).
Qed.
End Run.

Theorem beta k y t mode env ps g cheap f n bi A :
  whnf_core_step (checker_mode mode f env ps) f env ps cheap g
     (EApp (ELam n bi A y) t)=
  whnf_core_step (checker_mode mode f env ps) f env ps cheap g
     (EApp (ELam n bi A (reduce k y)) t).
Proof.
  change (whnf_core_method (checker_mode mode (S f) env ps) cheap g
            (core_apps (ELam n bi A y) [t])=
          whnf_core_method (checker_mode mode (S f) env ps) cheap g
            (core_apps (ELam n bi A (reduce k y)) [t])).
  rewrite !batch. unfold core_beta. cbn [core_beta_collect].
  rewrite !finish,!instantiate_many_single. apply inside.
Qed.

Theorem rounds k y t mode env ps g f m n bi A :
  run_whnf_rounds m (step mode env ps g f) (EApp (ELam n bi A y) t)=
  run_whnf_rounds m (step mode env ps g f) (EApp (ELam n bi A (reduce k y)) t).
Proof.
  destruct m;[reflexivity|]. cbn [run_whnf_rounds]. unfold step,whnf_round_step.
  now rewrite (@beta k y t mode env ps g false f n bi A).
Qed.

Definition lambda b:=ELam NameAnon BDefault (ESort LZero) b.
Definition id:=lambda (EBVar 0).
Definition risky:=EApp (EApp (lambda (EBVar 1)) id) id.
Definition guessed:=EMData (core_beta (lambda (EBVar 1)) [id;id]).

(** Substituting for the outer parameter exposes a second lambda in
    the very same batch. Precomputing that batch would charge twice. *)
Example missed mode env ps g cheap :
  next risky=None /\
  whnf_core_method (checker_mode mode 2 env ps) cheap g (instantiate risky id)=Accept id /\
  whnf_core_method (checker_mode mode 2 env ps) cheap g (instantiate guessed id)=Decline OutOfFuel.
Proof. repeat split. Qed.

Example together :
  next (EApp (EApp (lambda (lambda (EBVar 1))) id) id)=Some id.
Proof. reflexivity. Qed.

Definition self:=lambda (EApp (EBVar 0) (EBVar 0)).
Definition omega:=EApp self self.
Lemma forever k : reduce (S k) omega=EMData (reduce k omega).
Proof. reflexivity. Qed.

Theorem no_bound k : reduce (S k) omega<>reduce k omega.
Proof.
  induction k;[discriminate|]. rewrite !forever. intro eq. injection eq. exact IHk.
Qed.

Print Assumptions block.
Print Assumptions opening.
Print Assumptions apps.
Print Assumptions finish.
Print Assumptions neutral.
Print Assumptions collect.
Print Assumptions spine.
Print Assumptions rebuild.
Print Assumptions nonempty.
Print Assumptions batch.
Print Assumptions single.
Print Assumptions inside.
Print Assumptions beta.
Print Assumptions rounds.
Print Assumptions missed.
Print Assumptions together.
Print Assumptions forever.
Print Assumptions no_bound.

(** Retain only dependencies of the source expression. *)
Section Uses.
Variable P:name->Prop.
Local Abbreviation refs := (Chronology.uses P).
Lemma sequence xs b : Forall refs xs -> refs b -> refs (subst_many 0 xs b).
Proof.
  assert (each:forall i,Forall refs xs -> refs b -> refs (subst_many i xs b)).
  { induction xs as [|a xs ih];intros i names seen.
    - now rewrite subst_many_nil.
    - rewrite ArrowReader.many_cons. apply Swap.replace_uses.
      + exact (Forall_inv names).
      + apply ih;[now apply Forall_inv_tail in names|exact seen]. }
  apply each.
Qed.

Lemma application h xs : refs (core_apps h xs) <-> refs h /\ Forall refs xs.
Proof.
  induction xs as [|a xs ih] in h|-*.
  - split;[intro ok;split;[assumption|constructor]|intros [ok _];assumption].
  - change (refs (core_apps (EApp h a) xs) <-> refs h /\ Forall refs (a::xs)).
    rewrite ih,Forall_cons_iff. cbn [Chronology.uses]. tauto.
Qed.

Lemma prefix h args vs :
  refs h -> Forall refs args -> Forall refs vs -> refs (core_beta_collect h args vs).
Proof.
  assert (sub:forall xs b,Forall refs xs -> refs b -> refs (instantiate_many b xs)).
  { intros [|a xs] b ok hit;[exact hit|now apply sequence]. }
  induction args as [|a args ih] in vs,h|-*;intros used arg vals.
  - rewrite finish. now apply sub.
  - destruct h;try (rewrite neutral by reflexivity;apply application;split;[now apply sub|exact arg]).
    cbn [Chronology.uses] in used. apply ih;[tauto|now apply Forall_inv_tail in arg|].
    constructor;[exact (Forall_inv arg)|assumption].
Qed.

Lemma keeps y z : next y=Some z -> refs y -> refs z.
Proof.
  destruct y;try discriminate.
  - pose proof (rebuild (EApp y1 y2) []) as back.
    unfold next. destruct (core_spine (EApp y1 y2) []) as [h args].
    destruct h;try discriminate. destruct args as [|a xs];[discriminate|].
    destruct (guarded h2 xs 1);[|discriminate]. injection 1 as <-.
    change (core_apps (ELam n b h1 h2) (a::xs)=EApp y1 y2) in back.
    rewrite <-back,application. intros [fn args]. apply prefix;[assumption|assumption|constructor].
  - injection 1 as <-. intros [_ [v body]]. now apply Swap.replace_uses.
  - injection 1 as <-. trivial.
Qed.

Theorem uses k y : refs y -> refs (reduce k y).
Proof.
  induction k in y|-*;[trivial|].
  cbn [reduce]. destruct (next y) eqn:E;[|trivial]. intro ok. apply IHk. exact (@keeps y e E ok).
Qed.
End Uses.

Print Assumptions sequence.
Print Assumptions application.
Print Assumptions prefix.
Print Assumptions keeps.
Print Assumptions uses.
