(** All serial record builders respect pointwise equality of table lookups.
    No functional-extensionality axiom is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes ExportC.
Import ListNotations ScanTypes ExportC.
Unset Implicit Arguments.
Module ExportLookupCongruence.
Lemma bind_eq A B(r s:Result A)(f g:A->Result B):r=s->(forall v,f v=g v)->bind r f=bind s g.
Proof. intros-> Equal;destruct s;cbn[bind];[reflexivity|apply Equal]. Qed.
Lemma map_eq A B(f g:A->Result B)xs:(forall x,f x=g x)->mapM f xs=mapM g xs.
Proof.
 intro Equal;induction xs as[|x xs IH];cbn[mapM];[reflexivity|].
 rewrite Equal,IH;reflexivity.
Qed.
Section Lookups.
Variables a b:Lk.
Hypotheses(Hn:forall j,name a j=name b j)(Hl:forall j,level a j=level b j)(He:forall j,expr a j=expr b j).
Lemma names r:nameOf a r=nameOf b r.
Proof. destruct r;cbn[nameOf];rewrite Hn;reflexivity. Qed.
Lemma levels r:levelOf a r=levelOf b r.
Proof. destruct r;cbn[levelOf];rewrite ?Hn,?Hl;reflexivity. Qed.
Lemma expressions r:exprOf a r=exprOf b r.
Proof.
 destruct r;cbn[exprOf];rewrite ?Hn,?Hl,?He;try reflexivity.
 rewrite(map_eq nat Level(level a)(level b)us Hl);reflexivity.
Qed.
Lemma cv r:cvOf a r=cvOf b r.
Proof. unfold cvOf;rewrite Hn,He,(map_eq nat Name(name a)(name b)(cvLevelParams r)Hn);reflexivity. Qed.
Lemma rule r:ruleOf a r=ruleOf b r.
Proof. unfold ruleOf;rewrite Hn,He;reflexivity. Qed.
Lemma type_ctors nPd allNames allCtors owner ns:forall j,
 orderTypeCtors a nPd allNames allCtors owner ns j=orderTypeCtors b nPd allNames allCtors owner ns j.
Proof.
 induction ns as[|n ns IH];intro j;cbn[orderTypeCtors];[reflexivity|].
 destruct(findLastCtor n allNames allCtors)as[c|];[|reflexivity].
 apply bind_eq;[reflexivity|intro].
 apply bind_eq;[destruct(ctorInduct c);[rewrite Hn;reflexivity|reflexivity]|intro].
 rewrite He;apply bind_eq;[reflexivity|intro ty].
 destruct(Nat.eqb(nPd+ctorNumFields c)(indPiTeleLen ty));[rewrite IH;reflexivity|reflexivity].
Qed.
Lemma ctors nPd allNames allCtors owners:forall listed,
 orderCtors a nPd allNames allCtors owners listed=orderCtors b nPd allNames allCtors owners listed.
Proof.
 induction owners as[|owner owners IH];intros[|ns listed];cbn[orderCtors];try reflexivity.
 rewrite type_ctors,IH;reflexivity.
Qed.
Lemma recursor params nTypes nCtors kE tyNames tyTypes r:
 validateRec a params nTypes nCtors kE tyNames tyTypes r=validateRec b params nTypes nCtors kE tyNames tyTypes r.
Proof. unfold validateRec;rewrite Hn;reflexivity. Qed.
Lemma inductive tys cts rcs:validateInd a tys cts rcs=validateInd b tys cts rcs.
Proof.
 unfold validateInd;destruct(existsb typeIsUnsafe tys);[reflexivity|].
 destruct(negb(forallb(Nat.eqb(hd 0(map typeNumParams tys)))(map typeNumParams tys)));[reflexivity|].
 apply bind_eq;[apply map_eq;intro;apply Hn|intro tyNames].
 apply bind_eq;[apply map_eq;intro;apply He|intro tyTypes].
 apply bind_eq;[apply map_eq;intro;apply map_eq;exact Hn|intro listed].
 apply bind_eq;[apply map_eq;intro;apply Hn|intro ctorNames].
 destruct(negb(Name_nodup(concat listed)));[reflexivity|].
 destruct(negb(Nat.eqb(length(concat listed))(length cts)));[reflexivity|].
 apply bind_eq;[apply ctors|intro ordered].
 apply bind_eq;[apply map_eq;intro;apply recursor|intro;reflexivity].
Qed.
Lemma block tys cts rcs nPd:indBlockOf a tys cts rcs nPd=indBlockOf b tys cts rcs nPd.
Proof.
 unfold indBlockOf.
 apply bind_eq;[apply map_eq;intro;rewrite cv;reflexivity|intro types].
 apply bind_eq;[apply map_eq;intro;rewrite cv;reflexivity|intro constructors].
 apply bind_eq;[|intro;reflexivity].
 apply map_eq;intro r;apply bind_eq;[apply map_eq;apply rule|intro rules;rewrite cv;reflexivity].
Qed.
Theorem declaration r:declOf a r=declOf b r.
Proof.
 destruct r;cbn[declOf];try(rewrite cv;apply bind_eq;[reflexivity|intro c]).
 - reflexivity.
 - rewrite He;reflexivity.
 - rewrite He;reflexivity.
 - rewrite He;reflexivity.
 - reflexivity.
 - rewrite inductive;apply bind_eq;[reflexivity|intros[ordered nPd];apply block].
Qed.
End Lookups.
End ExportLookupCongruence.
Print Assumptions ExportLookupCongruence.declaration.
