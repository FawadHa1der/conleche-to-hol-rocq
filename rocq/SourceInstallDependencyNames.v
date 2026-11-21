(** Exact ParInstall depNames traversal: constants and literals are
    processed even if repeated; only compound nodes use the seen set.
    Theorem values are deliberately absent from install dependencies. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality CoreNative CoreLiteralGuards SourcePins.
Import ListNotations CoreNative CoreLiteralGuards.
Unset Implicit Arguments.
Module SourceInstallDependencyNames.
Definition State:=(list Expr*list Name)%type.
Fixpoint go(seen:list Expr)(acc:list Name)(e:Expr):State:=match e with
 |EConst n _=>(seen,acc++[n])
 |EBVar _|ESort _=>(seen,acc)
 |ELit(LitNat _)=>(seen,acc++[natName])
 |ELit(LitStr _)=>(seen,acc++[stringName;charName;listName])
 |EFVar _ ty=>if in_dec expr_eq_dec e seen then(seen,acc)else go(e::seen)acc ty
 |EApp f a|ELam f a|EForall f a=>if in_dec expr_eq_dec e seen then(seen,acc)else
   let '(s,ns):=go(e::seen)acc f in go s ns a
 |ELet ty v b=>if in_dec expr_eq_dec e seen then(seen,acc)else
   let '(s,ns):=go(e::seen)acc ty in let '(s',ns'):=go s ns v in go s' ns' b
 |EProj n _ x=>if in_dec expr_eq_dec e seen then(seen,acc)else go(e::seen)(acc++[n])x end.
Definition basis:list Name:=[natName;natZeroName;natSuccName;stringName;stringOfListName;listName;
 listNilName;listConsName;charName;charOfNatName;eqName;SourcePins.andName;boolName].
Definition expressions d:list Expr*list Name:=match d with
 |DeclDefn cv value _|DeclOpaque cv value=>([cv_type cv;value],[cv_name cv])
 |DeclThm cv _|DeclAxiom cv|DeclQuot _ cv=>([cv_type cv],[cv_name cv])
 |DeclBasis _=>([],[])
 |DeclInd block _=>(map(fun ci=>cv_type(toConstantVal ci))block,map ci_name block)end.
Definition names d:=let(es,own):=expressions d in
 snd(fold_left(fun st e=>go(fst st)(snd st)e)es([],basis++own)).
Theorem accumulator : forall e seen acc,exists added,snd(go seen acc e)=acc++added.
Proof.
  induction e;intros seen acc;cbn[go];try(destruct(in_dec expr_eq_dec _ seen));
    try(exists[];cbn[snd];rewrite app_nil_r;reflexivity).
  - apply IHe.
  - exists[n];reflexivity.
  - destruct(IHe1(EApp e1 e2::seen)acc)as[a ha].
    destruct(go(EApp e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(ELam e1 e2::seen)acc)as[a ha].
    destruct(go(ELam e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(EForall e1 e2::seen)acc)as[a ha].
    destruct(go(EForall e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(ELet e1 e2 e3::seen)acc)as[a ha].
    destruct(go(ELet e1 e2 e3::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];destruct(go s ns e2)as[s' ns'];cbn[snd]in hb.
    destruct(IHe3 s' ns')as[c hc];exists(a++b++c);rewrite hc,hb,ha,!app_assoc;reflexivity.
  - destruct l;[exists[natName]|exists[stringName;charName;listName]];reflexivity.
  - destruct(IHe(EProj n n0 e::seen)(acc++[n]))as[a ha];exists(n::a);rewrite ha,<-app_assoc;reflexivity.
Qed.
Theorem theorem_value_irrelevant cv left right:names(DeclThm cv left)=names(DeclThm cv right).
Proof. reflexivity. Qed.
Example repeated_constant:go[][ ](EApp(EConst natName[])(EConst natName[]))=
 ([EApp(EConst natName[])(EConst natName[])],[natName;natName]).
Proof. vm_compute;reflexivity. Qed.
Example string_support:snd(go[][](ELit(LitStr[])))=[stringName;charName;listName].
Proof. reflexivity. Qed.
End SourceInstallDependencyNames.
Print Assumptions SourceInstallDependencyNames.accumulator.
