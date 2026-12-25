(** Binary cost and exact residual for a first-visible chronological
    table. The stored summaries contain no expansion trace. A terminal,
    outside declaration or absent name leaves its entire argument
    untouched, regardless of what later calls would have done. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Declarations.
From Front Require Import HeadScan HeadPath HeadDecide HeadDecision.
From Bridge Require Chronology RankPaths.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition cost := (N * list name)%type.
Definition rows := list (name * cost).
Definition block (n:name) : cost := (0%N,[n]).
Definition bump (q:cost) : cost := (N.succ (fst q),snd q).

Fixpoint lookup (ds:rows) n : cost :=
  match ds with
  | []=>block n
  | (x,q)::ds=>if name_eqb n x then q else lookup ds n
  end.

Fixpoint plan ds (w:list name) : cost :=
  match w with
  | []=>(0%N,[])
  | n::t=>let '(k,r):=lookup ds n in
    match r with
    | []=>let '(p,u):=plan ds t in ((k+p)%N,u)
    | _::_=>(k,r++t)
    end
  end.

Definition charge ds n cmd :=
  match cmd with
  | Some (Forward u)=>bump (plan ds u)
  | _=>block n
  end.

Fixpoint table env : rows :=
  match env with
  | []=>[]
  | d::e=>let ds:=table e in let n:=decl_name d in
      let q:=charge ds n (read [d] n) in (n,q)::ds
  end.

Lemma size env : length (table env)=length env.
Proof. induction env;cbn [length table];congruence. Qed.

Lemma ext ds es u :
  (forall n,In n u -> lookup ds n=lookup es n) -> plan ds u=plan es u.
Proof.
  induction u as [|n t ih];intro same;[reflexivity|].
  cbn [plan]. now rewrite (same _ (or_introl eq_refl)),(ih (fun x m=>same x (or_intror m))).
Qed.

Lemma drop d env x :
  Chronology.stamp (d::env) x < S (length env) ->
  lookup (table (d::env)) x=lookup (table env) x /\
  Chronology.stamp (d::env) x=Chronology.stamp env x.
Proof.
  cbn [Chronology.stamp table lookup]. destruct (name_eqb _ _);[lia|auto].
Qed.

Lemma under d env n u :
  (forall x,In x u -> Chronology.stamp (d::env) x<Chronology.stamp (d::env) n) ->
  plan (table (d::env)) u=plan (table env) u.
Proof.
  intro strict. apply ext. intros x m. refine (proj1 (@drop d env x _)).
  eapply Nat.lt_le_trans;[exact (strict _ m)|exact (Chronology.range (d::env) n)].
Qed.

(** Restrict the order assumption to this one first hit. A suffix
    need not itself be ordered if an older bad hit was shadowed. *)
Lemma first env n :
  (forall u,read env n=Some (Forward u) ->
    forall x,In x u -> Chronology.stamp env x<Chronology.stamp env n) ->
  lookup (table env) n=charge (table env) n (read env n).
Proof.
  induction env as [|d env ih];intro dec;[reflexivity|].
  cbn [table lookup]. destruct (name_eqb n (decl_name d)) eqn:e.
  - apply name_eqb_eq in e. subst n.
    assert (same:read [d] (decl_name d)=read (d::env) (decl_name d)).
    { unfold read. cbn [find_decl]. now rewrite name_eqb_refl. }
    rewrite same at 1. change (charge (table env) (decl_name d) (read (d::env) (decl_name d))=
      charge (table (d::env)) (decl_name d) (read (d::env) (decl_name d))).
    destruct (read _ _) as [[| |u]|];try reflexivity.
    unfold charge. now rewrite (@under d env (decl_name d) u (dec u eq_refl)).
  - assert (same:read (d::env) n=read env n).
    { unfold read. cbn [find_decl]. now rewrite e. }
    rewrite same in *. assert (keep:Chronology.stamp (d::env) n=Chronology.stamp env n).
    { cbn [Chronology.stamp]. now rewrite e. }
    assert (prev:forall u,read env n=Some (Forward u) ->
      forall x,In x u -> Chronology.stamp env x<Chronology.stamp env n).
    { intros u get x m. pose proof (dec u get x m) as small.
      rewrite keep in small. pose proof (Chronology.range env n).
      rewrite (proj2 (@drop d env x ltac:(lia))) in small. exact small. }
    rewrite (ih prev). change (charge (table env) n (read env n)=charge (table (d::env)) n (read env n)).
    destruct (read env n) as [[| |u]|];try reflexivity.
    unfold charge. now rewrite (@under d env n u (dec u eq_refl)).
Qed.

Lemma append ds u t :
  plan ds (u++t)=
    let '(k,r):=plan ds u in
    match r with
    | []=>let '(p,v):=plan ds t in ((k+p)%N,v)
    | _::_=>(k,r++t)
    end.
Proof.
  induction u as [|n u ih].
  - cbn [List.app plan]. destruct (plan ds t). reflexivity.
  - cbn [List.app plan]. rewrite ih. destruct (lookup ds n) as [a [|x r]].
    + destruct (plan ds u) as [b [|y v]];[|reflexivity].
      destruct (plan ds t). now rewrite N.add_assoc.
    + cbn [List.app]. now rewrite app_assoc.
Qed.

Lemma cost_step env n u t :
  RankPaths.decreases env (Chronology.stamp env) -> read env n=Some (Forward u) ->
  plan (table env) (n::t)=bump (plan (table env) (u++t)).
Proof.
  intros dec get. cbn [plan]. rewrite (first env n (dec n)),get,append.
  unfold charge,bump. destruct (plan _ u) as [k [|x r]];[|reflexivity].
  destruct (plan _ t). cbn [fst snd]. now rewrite N.add_succ_l.
Qed.

Lemma path_cost env w ds r :
  RankPaths.decreases env (Chronology.stamp env) -> path env w ds r -> final env r ->
  plan (table env) w=(N.of_nat (length ds),r).
Proof.
  intros dec p. induction p as [w|n t u ds r get sub ih];intro last.
  - destruct w as [|n t];[reflexivity|]. cbn [plan]. rewrite (first env n (dec n)).
    cbn [final] in last. destruct (read env n) as [[| |u]|];try reflexivity;contradiction.
  - rewrite (@cost_step env n u t dec get),(ih last). cbn [length bump fst snd].
    now rewrite Nat2N.inj_succ.
Qed.

Lemma decreases env :
  Chronology.ordered env -> RankPaths.decreases env (Chronology.stamp env).
Proof.
  intros ord n u get x m. exact (proj1 (@Chronology.forwarding env ord n u get x m)).
Qed.

Theorem exact env w ds r :
  Chronology.ordered env -> decide env w=Some (ds,r) ->
  plan (table env) w=(N.of_nat (length ds),r).
Proof.
  intros ord hit. apply finite_iff in hit as [steps done].
  exact (@path_cost env w ds r (decreases ord) steps done).
Qed.

Theorem realize env w : Chronology.ordered env ->
  exists ds r,decide env w=Some (ds,r) /\ plan (table env) w=(N.of_nat (length ds),r).
Proof.
  intro ord. destruct (@RankPaths.finite env _ w (decreases ord)) as (ds & r & hit).
  exists ds,r. split;[assumption|exact (@exact env w ds r ord hit)].
Qed.

Theorem public f rs env w : check_declarations f [] rs=Accept env ->
  exists ds r,decide env w=Some (ds,r) /\ plan (table env) w=(N.of_nat (length ds),r).
Proof. intro ok. apply realize. exact (@Chronology.chronological f rs env ok). Qed.

(** A short admitted graph with a binary cost far beyond either
    public round limit. Do not evaluate its explicit expansion list. *)
Module Test.
Definition key i := NameNum NameAnon (N.of_nat i).
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition T := EPi NameAnon BDefault B B.
Definition body u := ELam NameAnon BDefault B (wrap u (EBVar 0)).
Definition req i u := InputDefinition HintOpaque (key i) [] T (body u) InputSafe.
Definition row i u := Build_declaration (key i) [] T (Some (body u)) DDefinition HintOpaque.
Fixpoint batch k :=
  match k with
  | 0=>[req 0 []]
  | S n=>batch n++[req k [key n;key n]]
  end.
Fixpoint graph k :=
  match k with
  | 0=>[row 0 []]
  | S n=>row k [key n;key n]::graph n
  end.
Definition stub := Build_declaration (key 65) [] T None DAssumption HintOpaque.
Definition env := stub::graph 64.
Definition query := [key 64;key 65;key 64].
Definition residual := [key 65;key 64].
End Test.

Example admitted :
  check_declarations 3 [] (Test.batch 64++[InputAxiom (Test.key 65) [] Test.T false])=Accept Test.env.
Proof. vm_compute. reflexivity. Qed.

Example exponential :
  plan (table Test.env) Test.query=(36893488147419103231%N,Test.residual).
Proof. vm_compute. reflexivity. Qed.

Theorem witness :
  exists ds,decide Test.env Test.query=Some (ds,Test.residual) /\
    N.of_nat (length ds)=36893488147419103231%N.
Proof.
  destruct (@public 3 _ Test.env Test.query admitted) as (ds & r & hit & cost).
  rewrite exponential in cost. injection cost as eq same. exists ds. split;[now rewrite same|now symmetry].
Qed.

(** A table can be acyclic yet face the wrong way. A later visible
    identity is absent when the older row's summary is calculated. *)
Example wrong_order :
  let a:=Test.key 0 in let b:=Test.key 1 in
  let env:=[Test.row 1 []; Test.row 0 [b]] in
  decide env [a]=Some ([a;b],[]) /\ plan (table env) [a]=(1%N,[b]).
Proof. vm_compute. split;reflexivity. Qed.

Print Assumptions size.
Print Assumptions ext.
Print Assumptions drop.
Print Assumptions under.
Print Assumptions first.
Print Assumptions append.
Print Assumptions cost_step.
Print Assumptions path_cost.
Print Assumptions decreases.
Print Assumptions exact.
Print Assumptions realize.
Print Assumptions public.
Print Assumptions admitted.
Print Assumptions exponential.
Print Assumptions witness.
Print Assumptions wrong_order.
