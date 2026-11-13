(** The actual parameter prefix of a generated container or ancestor
    call matches its executed node. Staged field/IH images disappear
    below the key scope; cached nodes use their real empty ancestor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeReadback SourceNodeMatch SourceCallNodeMatch
  CallSubstitutionSyntax CallLeafReadback RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedNodeMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity CallSubstitutionSyntax.
Theorem container_at:forall walkOps walkEnv ops env p tys ctx t prog mc n us np args fvs i vs,
  SourceNodeRuns.Runs walkOps walkEnv ctx t->SourcePosTree.occurrence t=prog->
  SourcePosTree.key t=mkNestKey n us(firstn np args)->
  majorMember mc=None->majorInd mc=n->majorNumParams mc=np->
  Forall(fun e=>fvarRange e<=hiAt ctx(length prog))(firstn np args)->
  let image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs in
  targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
    (firstn(majorNumParams mc)(map(replaceFVars image)args))=ret true->
  SourceNodeMatch.Matches ops env p tys ctx mc t.
Proof.
  intros walkOps walkEnv ops env p tys ctx t prog mc n us np args fvs i vs run occurrence key outside name params scopes image matched.
  assert(stack:exists extra,prog=extra++SourcePosTree.ancestor t).
  { destruct(proj1(proj2(proj2 run)))as[same|empty];[exists[];cbn;rewrite same;exact(eq_sym occurrence)|exists prog;rewrite empty,app_nil_r;reflexivity]. }
  destruct stack as[extra stack].
  apply(SourceCallNodeMatch.from_pre_at walkOps walkEnv ops env p tys ctx t run mc us
    (firstn(majorNumParams mc)(map(replaceFVars image)args))prog extra outside).
  - rewrite name;pose proof(proj1(proj2 run))as inside;rewrite key in inside;exact inside.
  - rewrite key;reflexivity.
  - exact matched.
  - exact stack.
  - rewrite params,firstn_map,length_map,key;reflexivity.
  - intros j a b left right;rewrite params,firstn_map,nth_error_map in left.
    rewrite key in right;cbn[keyArgs]in right;rewrite nth_error_map in right.
    destruct(nth_error(firstn np args)j)as[e|]eqn:found;try discriminate.
    inversion left;inversion right;subst a b.
    apply erased_sym;rewrite(SourceCallNodeMatch.replace_below e image(nestHoleImg ctx prog)(hiAt ctx(length prog))
      (proj1(Forall_forall _ _)scopes e(nth_error_In _ _ found))(CallLeafReadback.staged ctx prog fvs i vs));reflexivity.
Qed.
Theorem ancestor_at:forall walkOps walkEnv ops env p tys ctx t mc prog extra us pre suffix,
  SourceNodeRuns.Runs walkOps walkEnv ctx t->majorMember mc=None->
  In(majorInd mc)(map fst(SourcePosTree.group t))->us=keyLevels(SourcePosTree.key t)->
  prog=extra++SourcePosTree.ancestor t->
  pre=map(replaceFVars(nestHoleImg ctx prog))(keyArgs(SourcePosTree.key t))->
  majorNumParams mc=length pre->
  targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
    (firstn(majorNumParams mc)(pre++suffix))=ret true->
  SourceNodeMatch.Matches ops env p tys ctx mc t.
Proof.
  intros walkOps walkEnv ops env p tys ctx t mc prog extra us pre suffix run outside named levels stack prefix params matched.
  rewrite params,firstn_app,Nat.sub_diag in matched;cbn[firstn app]in matched.
  rewrite firstn_all,app_nil_r in matched.
  apply(SourceCallNodeMatch.from_pre_at walkOps walkEnv ops env p tys ctx t run mc us pre prog extra outside named levels matched stack).
  - rewrite prefix,length_map;reflexivity.
  - intros j a b left right;rewrite <-prefix in right;rewrite left in right;inversion right;reflexivity.
Qed.
Definition container (ops:CheckerOps)(env:Env):=container_at ops env ops env.
Definition ancestor (ops:CheckerOps)(env:Env):=ancestor_at ops env ops env.
End SourceGeneratedNodeMatch.
Print Assumptions SourceGeneratedNodeMatch.container.
Print Assumptions SourceGeneratedNodeMatch.ancestor.
