(** A stored presentation freezes its field and index readings. Later
    environment extensions therefore preserve it by retaining only the
    existing named former and constructor values; no checker callbacks or
    positivity walks are replayed in another environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics StoredLfpDatum.
Unset Implicit Arguments.
Module StoredLfpTransport.
Module D:=StoredLfpDatum.
Section Transport.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:D.Data V.
Variables(old next:Name->(Name->nat)->V).
Hypothesis members:forall m,m<D.members datum->forall psi,next(D.member datum m)psi=old(D.member datum m)psi.
Hypothesis constructors:forall c,c<D.width datum->forall j,j<D.constructorCount datum c->forall psi,
  next(D.constructorName datum c j)psi=old(D.constructorName datum c j)psi.
Theorem clause:D.Clause C M H datum old->D.Clause C M H datum next.
Proof.
  intros[hk hi hm ha hf hl hz hinj hctor hlen hps hpsinv hres hn hframe hfields];constructor;try assumption.
  - intros m hmb psi rho ps is hp his;rewrite(members m hmb psi);exact(hl m hmb psi rho ps is hp his).
  - intros c hc j psi rho ps fs t hp ht hfit.
    rewrite(constructors c hc j(proj1 hfit)psi);exact(hctor c hc j psi rho ps fs t hp ht hfit).
Qed.
End Transport.
End StoredLfpTransport.
Print Assumptions StoredLfpTransport.clause.
