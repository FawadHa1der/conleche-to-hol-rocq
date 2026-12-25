(** One bottom-up summary per row. Entries store binary expansion
    length, untouched residual, maximum depth charge, maximum before
    the final step, and metadata depth of that step. No expanded list
    is needed to decide which charge applies at release. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan HeadPath HeadDecide HeadDecision.
From Bridge Require Chronology RankPaths CostTable.
From Peel Require Strip Charge.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition cost := (N * list name * nat * nat * nat)%type.
Definition rows := list (name * cost).
Definition empty : cost := (0%N,[],0,0,0).
Definition block (n:name) : cost := (0%N,[n],0,0,0).
Definition one h : cost := (1%N,[],h+2,0,h).
Definition add (a b:cost) : cost :=
  let '(k,_,x,p,h):=a in
  let '(j,r,y,q,g):=b in
  if N.eqb k 0 then b else
  if N.eqb j 0 then (k,r,x,p,h) else ((k+j)%N,r,Nat.max x y,Nat.max x q,g).
Definition push (a:cost) t : cost :=
  let '(k,r,x,p,h):=a in (k,r++t,x,p,h).

Fixpoint lookup (ds:rows) n : cost :=
  match ds with
  | []=>block n
  | (x,q)::ds=>if name_eqb n x then q else lookup ds n
  end.

Definition more (q:cost) t after :=
  match q with
  | (_,[],_,_,_)=>add q after
  | _=>push q t
  end.

Fixpoint plan ds (w:list name) : cost :=
  match w with
  | []=>empty
  | n::t=>more (lookup ds n) t (plan ds t)
  end.

Definition charge ds n h cmd :=
  match cmd with
  | Some (Forward u)=>add (one h) (plan ds u)
  | _=>block n
  end.

(** Depth lookups use the original table. Only first-visible rows
    contribute, even if a shadowed row would have read another depth. *)
Fixpoint compile (fee:name->nat) env : rows :=
  match env with
  | []=>[]
  | d::e=>let ds:=compile fee e in let n:=decl_name d in
      let q:=charge ds n (fee n) (read [d] n) in (n,q)::ds
  end.
Definition table env := compile (Strip.depth env) (Strip.erase env).

Lemma size fee env : length (compile fee env)=length env.
Proof. induction env;cbn [length compile];congruence. Qed.

Lemma ext ds es u :
  (forall n,In n u -> lookup ds n=lookup es n) -> plan ds u=plan es u.
Proof.
  induction u as [|n t ih];intro same;[reflexivity|].
  cbn [plan]. now rewrite (same _ (or_introl eq_refl)),(ih (fun x m=>same x (or_intror m))).
Qed.

Section Ordered.
Variable fee:name->nat.

Lemma drop d env x :
  Chronology.stamp (d::env) x < S (length env) ->
  lookup (compile fee (d::env)) x=lookup (compile fee env) x /\
  Chronology.stamp (d::env) x=Chronology.stamp env x.
Proof.
  cbn [Chronology.stamp compile lookup]. destruct (name_eqb _ _);[lia|auto].
Qed.

Lemma under d env n u :
  (forall x,In x u -> Chronology.stamp (d::env) x<Chronology.stamp (d::env) n) ->
  plan (compile fee (d::env)) u=plan (compile fee env) u.
Proof.
  intro strict. apply ext. intros x m. refine (proj1 (@drop d env x _)).
  eapply Nat.lt_le_trans;[exact (strict _ m)|exact (Chronology.range (d::env) n)].
Qed.

Lemma first env n :
  (forall u,read env n=Some (Forward u) ->
    forall x,In x u -> Chronology.stamp env x<Chronology.stamp env n) ->
  lookup (compile fee env) n=charge (compile fee env) n (fee n) (read env n).
Proof.
  induction env as [|d env ih];intro dec;[reflexivity|].
  cbn [compile lookup]. destruct (name_eqb n (decl_name d)) eqn:e.
  - apply name_eqb_eq in e. subst n.
    assert (same:read [d] (decl_name d)=read (d::env) (decl_name d)).
    { unfold read. cbn [find_decl]. now rewrite name_eqb_refl. }
    rewrite same at 1. change (charge (compile fee env) (decl_name d) (fee (decl_name d))
      (read (d::env) (decl_name d))=
      charge (compile fee (d::env)) (decl_name d) (fee (decl_name d))
      (read (d::env) (decl_name d))).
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
    rewrite (ih prev).
    change (charge (compile fee env) n (fee n) (read env n)=
      charge (compile fee (d::env)) n (fee n) (read env n)).
    destruct (read env n) as [[| |u]|];try reflexivity.
    unfold charge. now rewrite (@under d env n u (dec u eq_refl)).
Qed.
End Ordered.

Lemma assoc a b c : add a (add b c)=add (add a b) c.
Proof.
  destruct a as [[[[k r] x] p] h],b as [[[[j t] y] q] g],c as [[[[i u] z] l] f].
  destruct k,j,i;cbn [add N.add N.eqb];now rewrite ?Nat.max_assoc,?Pos.add_assoc.
Qed.

Lemma advance a b t y : add a (more b t y)=more (add a b) t y.
Proof.
  destruct a as [[[[k r] x] p] h],b as [[[[j [|m u]] z] q] g].
  - unfold more at 1. rewrite assoc.
    destruct k,j;reflexivity.
  - destruct k,j;reflexivity.
Qed.

Lemma append ds u t :
  plan ds (u++t)=more (plan ds u) t (plan ds t).
Proof.
  induction u as [|n u ih].
  - cbn [List.app plan]. destruct (plan ds t) as [[[[k r] x] p] h]. reflexivity.
  - cbn [List.app plan]. rewrite ih. destruct (lookup ds n) as [[[[k [|m r]] x] p] h].
    + exact (advance (k,[],x,p,h) (plan ds u) t (plan ds t)).
    + cbn [more push List.app]. now rewrite app_assoc.
Qed.

Lemma cost_step fee env n u t :
  RankPaths.decreases env (Chronology.stamp env) -> read env n=Some (Forward u) ->
  plan (compile fee env) (n::t)=add (one (fee n)) (plan (compile fee env) (u++t)).
Proof.
  intros dec get. cbn [plan]. rewrite (first fee env n (dec n)),get,append.
  cbn [charge]. symmetry. apply advance.
Qed.

Definition report env ds r : cost :=
  (N.of_nat (length ds),r,Charge.high env ds,Charge.prior env ds,Charge.final_depth env ds).

Lemma cons env n ds r :
  add (one (Strip.depth env n)) (report env ds r)=report env (n::ds) r.
Proof.
  destruct ds as [|m ds].
  - unfold report,Charge.prior,Charge.final_depth. cbn [Charge.high]. now rewrite Nat.max_0_r.
  - unfold report. rewrite Charge.shorter,Charge.final_more.
    cbn [length Charge.high]. rewrite !Nat2N.inj_succ.
    remember (N.succ (N.of_nat (length ds))) as k.
    assert (pos:k<>0%N) by lia. destruct k;[contradiction|]. cbn [add one N.eqb]. now rewrite N.add_1_l.
Qed.

Lemma path_cost env w ds r :
  RankPaths.decreases (Strip.erase env) (Chronology.stamp (Strip.erase env)) ->
  path (Strip.erase env) w ds r -> final (Strip.erase env) r ->
  plan (table env) w=report env ds r.
Proof.
  unfold table. intros dec p. induction p as [w|n t u ds r get sub ih];intro last.
  - destruct w as [|n t];[reflexivity|]. cbn [plan].
    rewrite (first _ _ n (dec n)).
    cbn [final] in last. destruct (read _ n) as [[| |u]|];try reflexivity;contradiction.
  - rewrite (@cost_step (Strip.depth env) _ n u t dec get),(ih last). apply cons.
Qed.

Theorem exact env w ds r :
  Chronology.ordered (Strip.erase env) -> decide (Strip.erase env) w=Some (ds,r) ->
  plan (table env) w=(N.of_nat (length ds),r,Charge.high env ds,
                       Charge.prior env ds,Charge.final_depth env ds).
Proof.
  intros ord hit. apply finite_iff in hit as [steps done].
  exact (@path_cost env w ds r (CostTable.decreases ord) steps done).
Qed.

Theorem realize env w : Chronology.ordered (Strip.erase env) ->
  exists ds r,decide (Strip.erase env) w=Some (ds,r) /\
    plan (table env) w=(N.of_nat (length ds),r,Charge.high env ds,
                         Charge.prior env ds,Charge.final_depth env ds).
Proof.
  intro ord. destruct (@CostTable.realize (Strip.erase env) w ord) as (ds & r & hit & _).
  exists ds,r. split;[assumption|exact (@exact env w ds r ord hit)].
Qed.

Print Assumptions size.
Print Assumptions ext.
Print Assumptions drop.
Print Assumptions under.
Print Assumptions first.
Print Assumptions assoc.
Print Assumptions advance.
Print Assumptions append.
Print Assumptions cost_step.
Print Assumptions cons.
Print Assumptions path_cost.
Print Assumptions exact.
Print Assumptions realize.
