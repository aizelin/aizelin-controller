**Français** · [English](conception.en.md)

# Conception

## Système
Un chariot sur une piste [0, L], en temps discret et en entiers. État : position `x`, vitesse `v`. Commande `u` (accélération, |u| ≤ U) ; perturbation `d` (|d| ≤ D, choisie par un adversaire, inconnue au moment de commander) avec 0 ≤ D < U.

Un pas : `v' = v + u + d`, puis `x' = x + v'`.

## Propriété de sûreté
Le chariot ne quitte jamais la piste (0 ≤ x ≤ L), pour toute suite de perturbations admissibles et quelle que soit la commande nominale (réglage, joystick, réseau de neurones : une entrée arbitraire).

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

## Gardes affaiblies
`spec/TestController.v` calcule les sorties de piste pour deux variantes : vérifier seulement la position suivante (sans distance d'arrêt), et ignorer la perturbation.

## Hors périmètre
Le modèle est le modèle : pas de dynamique continue, de latence de capteur, de bruit de mesure, ni de saturation de vitesse. Les valeurs sont des entiers dans les unités du capteur.
