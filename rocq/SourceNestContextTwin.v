(** Pointwise equality of nested contexts. Lookup functions need not be
    equal as values, so no functional-extensionality axiom is needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity BlockLookupCongruence.
Unset Implicit Arguments.
Module SourceNestContextTwin.
Import BlockPositivity.
Record Equal(a b:NestCtx):Prop:=mkEqual{
 names:ctxNames a=ctxNames b;lps:ctxLps a=ctxLps b;
 num_params:ctxNumParams a=ctxNumParams b;num_indices:ctxNumIndices a=ctxNumIndices b;
 params:ctxParams a=ctxParams b;sort:ctxSort a=ctxSort b;
 read:forall n,ctxFind a n=ctxFind b n}.
Section Contexts.
Variables(a b:NestCtx).
Hypothesis Ctx:Equal a b.
Theorem hi n:hiAt a n=hiAt b n.
Proof. unfold hiAt;rewrite(names a b Ctx),(num_params a b Ctx);reflexivity. Qed.
Theorem holes_root:rootHoles a=rootHoles b.
Proof. unfold rootHoles;rewrite(names a b Ctx),(lps a b Ctx),(params a b Ctx),(num_params a b Ctx);reflexivity. Qed.
Theorem hole prog i:nestHoleAt a prog i=nestHoleAt b prog i.
Proof. unfold nestHoleAt;rewrite holes_root,(num_params a b Ctx);reflexivity. Qed.
Theorem replace f g:(forall i,f i=g i)->forall e,replaceFVars f e=replaceFVars g e.
Proof. intros Read e;induction e;cbn[replaceFVars];try congruence;rewrite Read;reflexivity. Qed.
Theorem image prog:forall i,nestHoleImg a prog i=nestHoleImg b prog i.
Proof.
 induction prog as[|h prog IH];intro i;cbn[nestHoleImg].
 - rewrite(num_params a b Ctx),hi,(names a b Ctx),(lps a b Ctx),(params a b Ctx);reflexivity.
 - rewrite hi,IH.
   assert(Images:map(replaceFVars(nestHoleImg a prog))(keyArgs(holeKey h))=
     map(replaceFVars(nestHoleImg b prog))(keyArgs(holeKey h))).
   { apply map_ext;intro e;apply replace;exact IH. }
   rewrite Images;reflexivity.
Qed.
Theorem ctor prog hi us ds cv nds cur:nestCtorNf a prog hi us ds cv nds cur=nestCtorNf b prog hi us ds cv nds cur.
Proof.
 unfold nestCtorNf;f_equal.
 - apply map_ext;intro e;apply replace,image.
 - apply replace,image.
Qed.
Theorem root_params ds:rootParams a ds=rootParams b ds.
Proof. unfold rootParams;rewrite hi;reflexivity. Qed.
Theorem walk_stack prog ds:nestWalkStack a prog ds=nestWalkStack b prog ds.
Proof. unfold nestWalkStack;rewrite root_params;reflexivity. Qed.
Theorem uniform css:nestUniform a css=nestUniform b css.
Proof.
 unfold nestUniform,nestUniformOk,nestRootCanon;rewrite(names a b Ctx),(lps a b Ctx),(num_params a b Ctx),hi;reflexivity.
Qed.
Theorem container c:nestContainer a c=nestContainer b c.
Proof. apply BlockLookupCongruence.container;exact(read a b Ctx). Qed.
Theorem arity c:nestArity a c=nestArity b c.
Proof. unfold nestArity;rewrite(read a b Ctx);reflexivity. Qed.
Theorem mates c:nestFrameMates a c=nestFrameMates b c.
Proof. unfold nestFrameMates,nestBlockOf;rewrite(read a b Ctx);reflexivity. Qed.
End Contexts.
End SourceNestContextTwin.
Print Assumptions SourceNestContextTwin.ctor.
Print Assumptions SourceNestContextTwin.container.
