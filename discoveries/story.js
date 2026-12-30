"use strict";
const $ = id => document.getElementById(id);
function inputMode(built) {
  $("known").setAttribute("aria-pressed", String(built));
  $("unknown").setAttribute("aria-pressed", String(!built));
  $("machine").innerHTML = built ? "D (C p)<br>→ (λ _ : Prop, Sort 2) p<br>→ Sort 2" : "D b<br>→ D (C (proj₀ b))<br>→ Sort 2";
  $("rules").innerHTML = built ? "D (C p)<br>≡ (λ _ : Prop, Sort 2) p<br>≡ Sort 2" : "D b<br>↛ Sort 2";
  $("machineNote").textContent = built ? "The field is already available. No projection is needed." : "Reconstruct the box. Its recipe ignores the new projection.";
  $("ruleNote").textContent = built ? "Iota supplies the field. Beta applies the constant recipe." : "The recursor needs constructor evidence. A generic variable supplies none.";
  $("verdict").textContent = built ? "Both paths give the same answer on a constructor." : "The checker accepts a comparison that the rules cannot derive.";
  $("verdict").classList.toggle("alert", !built);
}
$("known").addEventListener("click", () => inputMode(true));
$("unknown").addEventListener("click", () => inputMode(false));
const imax = (x,y) => y===0 ? 0 : Math.max(x,y);
function updateLevels(){
  const p = Number($("level").value);
  $("pVal").value = String(p);
  $("aVal").textContent = p+1;
  $("bVal").textContent = 1 + imax(p,p);
  $("cVal").textContent = Math.max(1,imax(p+1,p));
  $("arm").textContent = p===0 ? "At zero, the constant 1 wins. The guarded arm switches off." :
    "At p = "+p+", the guarded arm gives "+(p+1)+" and beats the constant 1.";
}
function updateCopies(){
  const m = Number($("copies").value);
  $("times").value = String(m);
  $("atoms").textContent = (3 * 2**m + 2).toLocaleString("en-US");
  $("bits").textContent = "Inference fuel is "+(17+6*m)+". List length is 3 × 2^"+m+" + 2.";
}
$("level").addEventListener("input", updateLevels);
$("copies").addEventListener("input", updateCopies);
updateLevels();
updateCopies();
const links = Array.from(document.querySelectorAll("nav a"));
function locationMarker(){
  let selected = links[0];
  for (const link of links) if ($(link.hash.slice(1)).getBoundingClientRect().top < window.innerHeight*.35) selected = link;
  links.forEach(link => link===selected ? link.setAttribute("aria-current","location") : link.removeAttribute("aria-current"));
}
window.addEventListener("scroll",locationMarker,{passive:true});
locationMarker();
