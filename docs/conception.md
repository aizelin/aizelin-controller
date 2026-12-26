**Français** · [English](conception.en.md)

# Conception

## Système
Un chariot sur une piste [0, L], en temps discret et en entiers. État : position `x`, vitesse `v`. Commande `u` (accélération, |u| ≤ U) ; perturbation `d` (|d| ≤ D, choisie par un adversaire, inconnue au moment de commander) avec 0 ≤ D < U.

Un pas : `v' = v + u + d`, puis `x' = x + v'`.

## Propriété de sûreté
Depuis un état de l'invariant (tout état au repos sur la piste) et sous la condition sur les paramètres ci-dessous, le chariot ne quitte jamais la piste (0 ≤ x ≤ L) aux instants d'échantillonnage, pour toute suite de perturbations admissibles et quelle que soit la commande nominale (réglage, joystick, réseau de neurones : une entrée arbitraire).

## Invariant
Au freinage maximal, la décélération garantie est b = U − D. La distance encore parcourue depuis une vitesse w est la somme des vitesses des pas de freinage : dist(w) = (w − b) + (w − 2b) + … (termes positifs), soit, avec n = ⌊w / b⌋, dist(w) = n·w − b·n(n+1)/2.

`safe(x, v)` : dist(−v) ≤ x et x + dist(v) ≤ L. On peut encore s'arrêter avant chacun des deux murs.

## Filtre
La commande nominale saturée est appliquée si les deux perturbations extrêmes (d = −D et d = D) laissent l'état dans `safe` (l'état suivant est monotone en d : les extrêmes suffisent). Sinon le repli vise la vitesse D en direction du milieu de la piste.

Condition sur les paramètres : 2·margin ≤ L, avec margin = 2D + dist(2D). Elle assure que le repli conserve `safe` partout, y compris au voisinage d'un mur quand il faut repartir de l'autre côté.

## Ce qui est vérifié
- État initial : tout état au repos sur la piste vérifie `safe` (`safe_rest`).
- Tous les chemins : le repli conserve `safe` quel que soit d (`backup_safe`), donc le filtre aussi (`filter_safe`), donc toute exécution reste sur la piste (`run_in_track`).
- Exactitude de la garde : le filtre ne remplace la commande que si une perturbation admissible ferait sortir de `safe` (`filter_minimal`).
- Maximalité : hors de `safe`, une perturbation constante sort le chariot de la piste quelle que soit la loi de commande (`safe_iff_viable`). L'invariant n'est donc pas une approximation prudente : c'est le plus grand ensemble sûr.

## Théorème sur le binaire
`ctl_step_binary` (`proofs/ControllerE2E.v`) compose la preuve du code bedrock2 (`proofs/CtlStep.v`) avec la correction du compilateur (`compiler_correct_wp`). Il porte sur les 964 octets `binary_ctl` et sur `Run.run1 RV32IM` de la machine `Minimal` de riscv-coq.

Hypothèses sur l'état initial, pour tout état, toute adresse et toute mémoire restante `R` :
- Mémoire : le binaire en `p_funcs`, la zone de pile [`stack_lo`, `stack_hi`[, les 4 mots de `st` (`x`, `v`, commande nominale, sortie) et `R` sont deux à deux disjoints.
- Chargement : `p_funcs` multiple de 4 ; les octets du binaire sont exécutables.
- Pile : au moins 50 mots, taille multiple de 4.
- ABI : `pc` = `p_funcs` (point d'entrée de `ctl_step`), `nextPc` = `pc` + 4, `ra` = adresse de retour multiple de 4, `sp` = `stack_hi`, `a0` = `st`, `a1` = L, `a2` = U, `a3` = D, les 31 registres définis, trace de fuite présente (champ fantôme de riscv-coq).
- Physique : 0 ≤ D < U ≤ 8191, 0 ≤ L ≤ 32767, 2·margin ≤ L, (`x`, `v`) dans `safe` (mots signés).

Conclusion : après un nombre fini de pas sans échec, `pc` = adresse de retour ; le quatrième mot vaut `filter` ; binaire, entrées et `R` inchangés ; registres préservés hors `ra`, temporaires et arguments ; aucune entrée-sortie ; pour tout |d| ≤ D l'état suivant est dans `safe` et sur la piste.

`proofs/ControllerWitness.v` construit un état qui vérifie ces hypothèses, pour tout (`x`, `v`) de `safe`, avec L = 10000, U = 100, D = 10 (`ctl_step_binary_init`), et calcule deux exécutions sans passer par le compilateur prouvé.

## Gardes affaiblies
`spec/TestController.v` calcule les sorties de piste pour deux variantes : vérifier seulement la position suivante (sans distance d'arrêt), et ignorer la perturbation.

## Hors périmètre
Le modèle est le modèle : pas de dynamique continue, de latence de capteur, de bruit de mesure, ni de saturation de vitesse. Les valeurs sont des entiers dans les unités du capteur.
